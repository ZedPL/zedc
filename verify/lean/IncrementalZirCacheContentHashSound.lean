/-
  Wave 89 — Incremental ZIR/Object Content-Addressed Compilation Cache Soundness
  (`verify/lean/IncrementalZirCacheContentHashSound.lean`).

  Standalone, zero-trust Lean 4.36.0 formal proof (pure `Init` only; zero Mathlib; zero
  escape hatches: no `sorry`, no `admit`, no `axiom`, no `unsafe`, no `implemented_by`,
  no `partial`, no `native_decide`).

  Formalizes content-addressed incremental ZIR and native object compilation caching
  keyed by a domain-separated BLAKE3-style content hash over:
    1. Source digest (`srcDigest`)
    2. Transitive import interface digest (`ifaceDigest`) over the module dependency DAG
    3. Target ABI (`targetAbi`: arch, OS, calling convention, pointer width, opt level)
    4. Compiler version (`compilerVer`: major, minor, patch, ZIR schema version, stage tag)

  Main results:
  1. Prefix-free framing and global injectivity of canonical cache-key serialization
     (`frameChunk_prefix_free`, `encodeTargetAbi_injective`,
      `encodeCompilerVersion_injective`, `encodeCacheKeyInput_injective`).
  2. Content-addressed key injectivity under collision-free hashing
     (`computeCacheKey_injective`) and individual invalidation theorems for all four key
     components (`source_change_invalidates_key`, `iface_change_invalidates_key`,
      `target_abi_change_invalidates_key`, `compiler_version_change_invalidates_key`).
  3. Transitive import interface Merkle DAG digest (`transIfaceDigest`):
     - Single-hop and arbitrary-depth transitive interface change propagation
       (`direct_import_iface_change_invalidates_transDigest`,
        `transitive_path_iface_change_invalidates_transDigest`,
        `transitive_path_iface_change_invalidates_cache_key`).
     - Implementation-only edit immunity / incremental cutoff
       (`transIfaceDigest_private_src_edit_invariant`,
        `private_dep_edit_preserves_downstream_cache_hit`).
  4. Content-addressed ZIR/object cache soundness (`CacheWellFormed`):
     - Zero stale hits (`cache_hit_zero_stale`).
     - Exact equivalence of incremental compilation vs. clean from-scratch compilation
       (`incrementalCompile_exact_equiv`, `incrementalCompile_preserves_wellFormed`).
     - Soundness preservation under cache eviction/GC (`cacheEvict_preserves_wellFormed`,
       `cachePrune_preserves_wellFormed`) and arbitrary multi-step build sequences
       (`buildSequence_zero_stale_hits`).
  5. Five concrete negative-control refutation theorems (`neg_ctrl_1` .. `neg_ctrl_5`)
     proving that omitting source digest, omitting interface digest, hashing only direct
     imports (missing transitive depth-2 edits), omitting target ABI, or omitting compiler
     version causes stale cache hits.
  6. Six executable `rfl`/`decide` witnesses (`witness_1` .. `witness_6`) exercising a
     concrete 256-bit domain-separated hash mixer over multi-module build graphs.
-/

namespace IncrementalZirCacheContentHashSound

/-! ## 1. Core Domain Types: Digests, Target ABI, Compiler Version, and Key Inputs -/

/-- 256-bit content digest modeled as four 64-bit limbs (BLAKE3-style 32-byte digest). -/
structure Digest where
  w0 : Nat
  w1 : Nat
  w2 : Nat
  w3 : Nat
  deriving DecidableEq, Repr, BEq

/-- Canonical zero sentinel digest. -/
def Digest.zero : Digest := ⟨0, 0, 0, 0⟩

/-- Supported native/WASM target architectures. -/
inductive TargetArch where
  | x86_64
  | aarch64
  | wasm32
  | riscv64
  | riscv32
  deriving DecidableEq, Repr, BEq

/-- Supported target operating systems / runtime environments. -/
inductive TargetOs where
  | linux
  | darwin
  | windows
  | wasi
  | freestanding
  deriving DecidableEq, Repr, BEq

/-- Supported calling conventions / ABI variants. -/
inductive CallConv where
  | sysv
  | aapcs64
  | win64
  | wasmC
  | rvLp64d
  deriving DecidableEq, Repr, BEq

/-- Compiler optimization levels affecting ZIR/object codegen. -/
inductive OptLevel where
  | o0
  | o1
  | o2
  | o3
  deriving DecidableEq, Repr, BEq

/-- Full target ABI tuple included in every ZIR/object cache key. -/
structure TargetAbi where
  arch : TargetArch
  os : TargetOs
  callConv : CallConv
  ptrBits : Nat
  optLevel : OptLevel
  deriving DecidableEq, Repr, BEq

/-- Full compiler version & ZIR schema tuple included in every cache key. -/
structure CompilerVersion where
  major : Nat
  minor : Nat
  patch : Nat
  zirSchemaVer : Nat
  stageTag : Nat
  deriving DecidableEq, Repr, BEq

/-- Complete four-component content-addressed cache key input. -/
structure CacheKeyInput where
  srcDigest : Digest
  ifaceDigest : Digest
  targetAbi : TargetAbi
  compilerVer : CompilerVersion
  deriving DecidableEq, Repr, BEq

/-! ## 2. Canonical Domain-Separated Encoding & Prefix-Free Framing -/

def TargetArch.toNat : TargetArch → Nat
  | .x86_64 => 1
  | .aarch64 => 2
  | .wasm32 => 3
  | .riscv64 => 4
  | .riscv32 => 5

def TargetOs.toNat : TargetOs → Nat
  | .linux => 1
  | .darwin => 2
  | .windows => 3
  | .wasi => 4
  | .freestanding => 5

def CallConv.toNat : CallConv → Nat
  | .sysv => 1
  | .aapcs64 => 2
  | .win64 => 3
  | .wasmC => 4
  | .rvLp64d => 5

def OptLevel.toNat : OptLevel → Nat
  | .o0 => 0
  | .o1 => 1
  | .o2 => 2
  | .o3 => 3

theorem TargetArch.toNat_injective {a b : TargetArch} (h : a.toNat = b.toNat) : a = b := by
  cases a <;> cases b <;> simp [TargetArch.toNat] at h <;> rfl

theorem TargetOs.toNat_injective {a b : TargetOs} (h : a.toNat = b.toNat) : a = b := by
  cases a <;> cases b <;> simp [TargetOs.toNat] at h <;> rfl

theorem CallConv.toNat_injective {a b : CallConv} (h : a.toNat = b.toNat) : a = b := by
  cases a <;> cases b <;> simp [CallConv.toNat] at h <;> rfl

theorem OptLevel.toNat_injective {a b : OptLevel} (h : a.toNat = b.toNat) : a = b := by
  cases a <;> cases b <;> simp [OptLevel.toNat] at h <;> rfl

/-- Domain-separated length-prefixed chunk framing to eliminate concatenation ambiguity. -/
def frameChunk (tag : Nat) (payload : List Nat) : List Nat :=
  tag :: payload.length :: payload

/-- Prefix-freeness of length-prefixed domain-separated chunks: if two framed chunks
    with arbitrary suffixes serialize identically, their tags, payloads, and suffixes
    are all identical. -/
theorem frameChunk_prefix_free {t1 t2 : Nat} {p1 p2 s1 s2 : List Nat}
    (h : frameChunk t1 p1 ++ s1 = frameChunk t2 p2 ++ s2) :
    t1 = t2 ∧ p1 = p2 ∧ s1 = s2 := by
  simp only [frameChunk, List.cons_append] at h
  injection h with ht hrest
  injection hrest with hlen hbody
  have hp : p1 = p2 ∧ s1 = s2 := List.append_inj hbody hlen
  exact ⟨ht, hp.1, hp.2⟩

/-- Injectivity of `frameChunk` on equal tags. -/
theorem frameChunk_injective {t1 t2 : Nat} {p1 p2 : List Nat}
    (h : frameChunk t1 p1 = frameChunk t2 p2) : t1 = t2 ∧ p1 = p2 := by
  have h' : frameChunk t1 p1 ++ [] = frameChunk t2 p2 ++ [] := by
    simpa using h
  have ⟨ht, hp, _⟩ := frameChunk_prefix_free h'
  exact ⟨ht, hp⟩

/-- Canonical fixed-width encoding of a 256-bit digest. -/
def encodeDigest (d : Digest) : List Nat :=
  [d.w0, d.w1, d.w2, d.w3]

/-- Canonical fixed-width encoding of a `TargetAbi`. -/
def encodeTargetAbi (abi : TargetAbi) : List Nat :=
  [abi.arch.toNat, abi.os.toNat, abi.callConv.toNat, abi.ptrBits, abi.optLevel.toNat]

/-- Canonical fixed-width encoding of a `CompilerVersion`. -/
def encodeCompilerVersion (cv : CompilerVersion) : List Nat :=
  [cv.major, cv.minor, cv.patch, cv.zirSchemaVer, cv.stageTag]

/-- Domain-separated canonical encoding of `CacheKeyInput` with explicit magic header
    and component domain tags. -/
def encodeCacheKeyInput (inp : CacheKeyInput) : List Nat :=
  [0x5A495243, 1] ++
  frameChunk 10 (encodeDigest inp.srcDigest) ++
  frameChunk 20 (encodeDigest inp.ifaceDigest) ++
  frameChunk 30 (encodeTargetAbi inp.targetAbi) ++
  frameChunk 40 (encodeCompilerVersion inp.compilerVer)

theorem encodeDigest_injective {d1 d2 : Digest}
    (h : encodeDigest d1 = encodeDigest d2) : d1 = d2 := by
  cases d1; cases d2
  simp [encodeDigest] at h
  obtain ⟨h0, h1, h2, h3⟩ := h
  subst h0; subst h1; subst h2; subst h3
  rfl

theorem encodeTargetAbi_injective {a1 a2 : TargetAbi}
    (h : encodeTargetAbi a1 = encodeTargetAbi a2) : a1 = a2 := by
  cases a1; cases a2
  simp [encodeTargetAbi] at h
  obtain ⟨ha, ho, hc, hp, hl⟩ := h
  have ha' := TargetArch.toNat_injective ha
  have ho' := TargetOs.toNat_injective ho
  have hc' := CallConv.toNat_injective hc
  have hl' := OptLevel.toNat_injective hl
  subst ha'; subst ho'; subst hc'; subst hp; subst hl'
  rfl

theorem encodeCompilerVersion_injective {c1 c2 : CompilerVersion}
    (h : encodeCompilerVersion c1 = encodeCompilerVersion c2) : c1 = c2 := by
  cases c1; cases c2
  simp [encodeCompilerVersion] at h
  obtain ⟨h0, h1, h2, h3, h4⟩ := h
  subst h0; subst h1; subst h2; subst h3; subst h4
  rfl

/-- **Canonical Cache Key Serialization Injectivity**:
    Equal canonical encodings imply all four key fields (`srcDigest`, `ifaceDigest`,
    `targetAbi`, `compilerVer`) are propositionally identical. -/
theorem encodeCacheKeyInput_injective {k1 k2 : CacheKeyInput}
    (h : encodeCacheKeyInput k1 = encodeCacheKeyInput k2) : k1 = k2 := by
  cases k1 with | mk s1 i1 a1 c1 =>
  cases k2 with | mk s2 i2 a2 c2 =>
  simp only [encodeCacheKeyInput, List.append_assoc, List.cons_append, List.nil_append] at h
  injection h with _ h1
  injection h1 with _ h2
  have ⟨_, hs, h3⟩ := frameChunk_prefix_free h2
  have ⟨_, hi, h4⟩ := frameChunk_prefix_free h3
  have ⟨_, ha, h5⟩ := frameChunk_prefix_free h4
  have ⟨_, hc⟩ := frameChunk_injective h5
  have hs' := encodeDigest_injective hs
  have hi' := encodeDigest_injective hi
  have ha' := encodeTargetAbi_injective ha
  have hc' := encodeCompilerVersion_injective hc
  subst hs'; subst hi'; subst ha'; subst hc'
  rfl

/-! ## 3. Abstract Collision-Free Hash & Content-Addressed Cache Key -/

/-- Abstract cryptographic hash function mapping canonical `Nat` streams to 256-bit digests. -/
abbrev HashFn := List Nat → Digest

/-- Collision-resistance (injectivity on queried domain) for a hash function `H`. -/
def CollisionFree (H : HashFn) : Prop :=
  ∀ a b : List Nat, H a = H b → a = b

/-- Compute the content-addressed ZIR/object cache key for a `CacheKeyInput`. -/
def computeCacheKey (H : HashFn) (inp : CacheKeyInput) : Digest :=
  H (encodeCacheKeyInput inp)

/-- **Content-Addressed Cache Key Injectivity**:
    Under a collision-free hash `H`, equal cache keys guarantee identical `CacheKeyInput`. -/
theorem computeCacheKey_injective {H : HashFn} (hcf : CollisionFree H)
    {k1 k2 : CacheKeyInput} (heq : computeCacheKey H k1 = computeCacheKey H k2) :
    k1 = k2 :=
  encodeCacheKeyInput_injective (hcf _ _ heq)

/-- **Component Invalidation 1 (Source Digest)**:
    Any change to `srcDigest` strictly changes the content-addressed cache key. -/
theorem source_change_invalidates_key {H : HashFn} (hcf : CollisionFree H)
    {k1 k2 : CacheKeyInput} (hne : k1.srcDigest ≠ k2.srcDigest) :
    computeCacheKey H k1 ≠ computeCacheKey H k2 := by
  intro heq
  have hk := computeCacheKey_injective hcf heq
  exact hne (congrArg CacheKeyInput.srcDigest hk)

/-- **Component Invalidation 2 (Transitive Import Interface Digest)**:
    Any change to `ifaceDigest` strictly changes the content-addressed cache key. -/
theorem iface_change_invalidates_key {H : HashFn} (hcf : CollisionFree H)
    {k1 k2 : CacheKeyInput} (hne : k1.ifaceDigest ≠ k2.ifaceDigest) :
    computeCacheKey H k1 ≠ computeCacheKey H k2 := by
  intro heq
  have hk := computeCacheKey_injective hcf heq
  exact hne (congrArg CacheKeyInput.ifaceDigest hk)

/-- **Component Invalidation 3 (Target ABI)**:
    Any change to `targetAbi` (arch, OS, calling convention, pointer width, or opt level)
    strictly changes the content-addressed cache key. -/
theorem target_abi_change_invalidates_key {H : HashFn} (hcf : CollisionFree H)
    {k1 k2 : CacheKeyInput} (hne : k1.targetAbi ≠ k2.targetAbi) :
    computeCacheKey H k1 ≠ computeCacheKey H k2 := by
  intro heq
  have hk := computeCacheKey_injective hcf heq
  exact hne (congrArg CacheKeyInput.targetAbi hk)

/-- **Component Invalidation 4 (Compiler Version)**:
    Any change to `compilerVer` (major, minor, patch, ZIR schema, or stage tag)
    strictly changes the content-addressed cache key. -/
theorem compiler_version_change_invalidates_key {H : HashFn} (hcf : CollisionFree H)
    {k1 k2 : CacheKeyInput} (hne : k1.compilerVer ≠ k2.compilerVer) :
    computeCacheKey H k1 ≠ computeCacheKey H k2 := by
  intro heq
  have hk := computeCacheKey_injective hcf heq
  exact hne (congrArg CacheKeyInput.compilerVer hk)

/-! ## 4. Module Dependency Graph & Transitive Import Interface Merkle Digest -/

/-- Canonical numeric module identifier. -/
abbrev ModuleId := Nat

/-- A compilation unit: private source bytes, public exported interface bytes, and
    ordered direct import list. -/
structure ModuleUnit where
  srcBytes : List Nat
  exportedIface : List Nat
  imports : List ModuleId
  deriving DecidableEq, Repr, BEq

/-- Finite module dependency graph represented as an association list. -/
abbrev DepGraph := List (ModuleId × ModuleUnit)

/-- Lookup a module unit by ID in a dependency graph. -/
def lookupUnit : DepGraph → ModuleId → Option ModuleUnit
  | [], _ => none
  | (id, u) :: rest, m => if id = m then some u else lookupUnit rest m

/-- Content digest of a module's source bytes (domain tag `0x53524301`). -/
def unitSrcDigest (H : HashFn) (g : DepGraph) (m : ModuleId) : Digest :=
  match lookupUnit g m with
  | none => H (frameChunk 0x53524300 [m])
  | some u => H (frameChunk 0x53524301 u.srcBytes)

/-- Content digest of a module's own exported interface (domain tag `0x49464301`). -/
def unitIfaceDigest (H : HashFn) (g : DepGraph) (m : ModuleId) : Digest :=
  match lookupUnit g m with
  | none => H (frameChunk 0x49464300 [m])
  | some u => H (frameChunk 0x49464301 u.exportedIface)

/-- Fixed-width (9-element) encoding of a single imported module's Merkle record:
    `(depId, ownExportedIfaceDigest, depTransitiveIfaceDigest)`. -/
def encodeImportEntry (e : ModuleId × Digest × Digest) : List Nat :=
  [e.1, e.2.1.w0, e.2.1.w1, e.2.1.w2, e.2.1.w3, e.2.2.w0, e.2.2.w1, e.2.2.w2, e.2.2.w3]

/-- Fixed-stride concatenation of all direct import Merkle records. -/
def encodeImportEntries : List (ModuleId × Digest × Digest) → List Nat
  | [] => []
  | e :: es => encodeImportEntry e ++ encodeImportEntries es

theorem encodeImportEntry_injective {e1 e2 : ModuleId × Digest × Digest}
    (h : encodeImportEntry e1 = encodeImportEntry e2) : e1 = e2 := by
  rcases e1 with ⟨id1, ⟨a0, a1, a2, a3⟩, ⟨b0, b1, b2, b3⟩⟩
  rcases e2 with ⟨id2, ⟨c0, c1, c2, c3⟩, ⟨d0, d1, d2, d3⟩⟩
  simp [encodeImportEntry] at h
  obtain ⟨hid, h0, h1, h2, h3, h4, h5, h6, h7⟩ := h
  subst hid; subst h0; subst h1; subst h2; subst h3
  subst h4; subst h5; subst h6; subst h7
  rfl

theorem encodeImportEntries_injective :
    ∀ {xs ys : List (ModuleId × Digest × Digest)},
      encodeImportEntries xs = encodeImportEntries ys → xs = ys
  | [], [], _ => rfl
  | [], _ :: _, h => by simp [encodeImportEntries, encodeImportEntry] at h
  | _ :: _, [], h => by simp [encodeImportEntries, encodeImportEntry] at h
  | x :: xs, y :: ys, h => by
    simp only [encodeImportEntries] at h
    have hlen : (encodeImportEntry x).length = (encodeImportEntry y).length := by
      simp [encodeImportEntry]
    have ⟨hhead, htail⟩ := List.append_inj h hlen
    have hxy := encodeImportEntry_injective hhead
    have hxsys := encodeImportEntries_injective htail
    subst hxy; subst hxsys
    rfl

/-- Fuel-bounded recursive Merkle digest of the transitive import interfaces of module `m`.
    Each direct import contributes both its own `unitIfaceDigest` AND its recursive
    `transIfaceDigest`, so any change at arbitrary depth propagates to the root. -/
def transIfaceDigest (H : HashFn) (g : DepGraph) : Nat → ModuleId → Digest
  | 0, m => H (frameChunk 0x54524E00 [m])
  | fuel + 1, m =>
    match lookupUnit g m with
    | none => H (frameChunk 0x54524E02 [m])
    | some u =>
      let entries := u.imports.map (fun dep =>
        (dep, unitIfaceDigest H g dep, transIfaceDigest H g fuel dep))
      H (frameChunk 0x54524E01 (u.imports.length :: encodeImportEntries entries))

/-- Helper: if two `List.map` results are equal on the same list, then `f` and `g`
    agree on every element of the list. -/
theorem map_eq_implies_mem_eq {α β : Type} {f g : α → β} {xs : List α}
    (h : xs.map f = xs.map g) : ∀ x ∈ xs, f x = g x := by
  induction xs with
  | nil =>
    intro _ hx
    cases hx
  | cons a rest ih =>
    simp only [List.map_cons] at h
    injection h with hhead htail
    intro x hx
    cases hx with
    | head => exact hhead
    | tail _ hmem => exact ih htail x hmem

/-- **Direct Import Interface Change Propagation**:
    Under a collision-free hash `H`, if module `m` has the same direct import list in
    `g1` and `g2` and ANY direct import `dep` has a different `unitIfaceDigest`, then
    `m`'s `transIfaceDigest` strictly changes. -/
theorem direct_import_iface_change_invalidates_transDigest
    {H : HashFn} (hcf : CollisionFree H)
    {g1 g2 : DepGraph} {fuel : Nat} {m dep : ModuleId} {u1 u2 : ModuleUnit}
    (hl1 : lookupUnit g1 m = some u1)
    (hl2 : lookupUnit g2 m = some u2)
    (himp : u1.imports = u2.imports)
    (hmem : dep ∈ u1.imports)
    (hne : unitIfaceDigest H g1 dep ≠ unitIfaceDigest H g2 dep) :
    transIfaceDigest H g1 (fuel + 1) m ≠ transIfaceDigest H g2 (fuel + 1) m := by
  intro heq
  simp only [transIfaceDigest, hl1, hl2] at heq
  have hframe := hcf _ _ heq
  have ⟨_, hpay⟩ := frameChunk_injective hframe
  injection hpay with _ hentries
  have hmap := encodeImportEntries_injective hentries
  rw [← himp] at hmap
  have hdep := map_eq_implies_mem_eq hmap dep hmem
  have hdig : unitIfaceDigest H g1 dep = unitIfaceDigest H g2 dep :=
    congrArg (fun t => t.2.1) hdep
  exact hne hdig

/-- **Inductive Transitive Digest Propagation (1-Hop Lift)**:
    Under a collision-free hash `H`, if module `m` has the same direct import list in
    `g1` and `g2` and ANY direct import `dep` has a different `transIfaceDigest` at
    depth `fuel`, then `m`'s `transIfaceDigest` at depth `fuel + 1` strictly changes. -/
theorem direct_import_trans_change_propagates
    {H : HashFn} (hcf : CollisionFree H)
    {g1 g2 : DepGraph} {fuel : Nat} {m dep : ModuleId} {u1 u2 : ModuleUnit}
    (hl1 : lookupUnit g1 m = some u1)
    (hl2 : lookupUnit g2 m = some u2)
    (himp : u1.imports = u2.imports)
    (hmem : dep ∈ u1.imports)
    (hne : transIfaceDigest H g1 fuel dep ≠ transIfaceDigest H g2 fuel dep) :
    transIfaceDigest H g1 (fuel + 1) m ≠ transIfaceDigest H g2 (fuel + 1) m := by
  intro heq
  simp only [transIfaceDigest, hl1, hl2] at heq
  have hframe := hcf _ _ heq
  have ⟨_, hpay⟩ := frameChunk_injective hframe
  injection hpay with _ hentries
  have hmap := encodeImportEntries_injective hentries
  rw [← himp] at hmap
  have hdep := map_eq_implies_mem_eq hmap dep hmem
  have hdig : transIfaceDigest H g1 fuel dep = transIfaceDigest H g2 fuel dep :=
    congrArg (fun t => t.2.2) hdep
  exact hne hdig

/-- Shared dependency path of length `k ≥ 1` from `src` to `target` whose import edges
    exist identically in both graphs `g1` and `g2`. -/
inductive SharedDepPath (g1 g2 : DepGraph) : ModuleId → ModuleId → Nat → Prop where
  | direct {m dep : ModuleId} {u1 u2 : ModuleUnit}
      (hl1 : lookupUnit g1 m = some u1)
      (hl2 : lookupUnit g2 m = some u2)
      (himp : u1.imports = u2.imports)
      (hmem : dep ∈ u1.imports) :
      SharedDepPath g1 g2 m dep 1
  | step {m mid target : ModuleId} {k : Nat} {u1 u2 : ModuleUnit}
      (hl1 : lookupUnit g1 m = some u1)
      (hl2 : lookupUnit g2 m = some u2)
      (himp : u1.imports = u2.imports)
      (hmem : mid ∈ u1.imports)
      (hrest : SharedDepPath g1 g2 mid target k) :
      SharedDepPath g1 g2 m target (k + 1)

/-- **Arbitrary-Depth Transitive Interface Change Invalidation**:
    If `m` transitively imports `target` along a `k`-hop dependency path and `fuel ≥ k`,
    then any change to `target`'s `exportedIface` strictly changes `m`'s
    `transIfaceDigest` under a collision-free hash `H`. -/
theorem transitive_path_iface_change_invalidates_transDigest
    {H : HashFn} (hcf : CollisionFree H)
    {g1 g2 : DepGraph} {m target : ModuleId} {k : Nat}
    (hpath : SharedDepPath g1 g2 m target k)
    (hne : unitIfaceDigest H g1 target ≠ unitIfaceDigest H g2 target) :
    ∀ fuel, k ≤ fuel →
      transIfaceDigest H g1 fuel m ≠ transIfaceDigest H g2 fuel m := by
  induction hpath with
  | direct hl1 hl2 himp hmem =>
    intro fuel hle
    cases fuel with
    | zero => cases hle
    | succ f =>
      exact direct_import_iface_change_invalidates_transDigest hcf hl1 hl2 himp hmem hne
  | step hl1 hl2 himp hmem _ ih =>
    intro fuel hle
    cases fuel with
    | zero => cases hle
    | succ f =>
      have hle' : _ ≤ f := Nat.le_of_succ_le_succ hle
      have hmid := ih hne f hle'
      exact direct_import_trans_change_propagates hcf hl1 hl2 himp hmem hmid

/-- Interface-and-topology equivalence between two dependency graphs: every module has
    the exact same `exportedIface` and `imports` list, while private `srcBytes` may differ
    arbitrarily. -/
def IfaceTopologyEq (g1 g2 : DepGraph) : Prop :=
  ∀ m : ModuleId,
    match lookupUnit g1 m, lookupUnit g2 m with
    | none, none => True
    | some u1, some u2 => u1.exportedIface = u2.exportedIface ∧ u1.imports = u2.imports
    | _, _ => False

theorem unitIfaceDigest_eq_of_ifaceTopologyEq {H : HashFn} {g1 g2 : DepGraph}
    (heq : IfaceTopologyEq g1 g2) (m : ModuleId) :
    unitIfaceDigest H g1 m = unitIfaceDigest H g2 m := by
  have hm := heq m
  simp only [unitIfaceDigest]
  cases h1 : lookupUnit g1 m <;> cases h2 : lookupUnit g2 m
  · rfl
  · rw [h1, h2] at hm; exact False.elim hm
  · rw [h1, h2] at hm; exact False.elim hm
  · rw [h1, h2] at hm
    dsimp only at hm ⊢
    rw [hm.1]

/-- **Implementation-Only Edit Immunity (Incremental Cutoff Theorem)**:
    If dependencies only modify their private implementation (`srcBytes`) while preserving
    `exportedIface` and `imports`, then `transIfaceDigest` is invariant for EVERY module
    at EVERY depth `fuel`. Downstream modules therefore avoid false invalidation! -/
theorem transIfaceDigest_private_src_edit_invariant {H : HashFn} {g1 g2 : DepGraph}
    (heq : IfaceTopologyEq g1 g2) :
    ∀ fuel m, transIfaceDigest H g1 fuel m = transIfaceDigest H g2 fuel m := by
  intro fuel
  induction fuel with
  | zero =>
    intro m; rfl
  | succ f ih =>
    intro m
    have hm := heq m
    simp only [transIfaceDigest]
    cases h1 : lookupUnit g1 m <;> cases h2 : lookupUnit g2 m
    · rfl
    · rw [h1, h2] at hm; exact False.elim hm
    · rw [h1, h2] at hm; exact False.elim hm
    · rw [h1, h2] at hm
      dsimp only at hm ⊢
      obtain ⟨_, himp⟩ := hm
      rw [himp]
      congr 1
      congr 1
      congr 1
      congr 1
      apply List.map_congr_left
      intro dep _
      rw [unitIfaceDigest_eq_of_ifaceTopologyEq heq dep, ih dep]

/-! ## 5. Compilation Semantics & Content-Addressed ZIR/Object Cache -/

/-- Compiled output artifact bundling ZIR digest and emitted object bytes. -/
structure Artifact where
  zirDigest : Digest
  objBytes : List Nat
  deriving DecidableEq, Repr, BEq

/-- Complete compilation request for a single module in a build graph. -/
structure CompileRequest where
  modId : ModuleId
  graph : DepGraph
  fuel : Nat
  targetAbi : TargetAbi
  compilerVer : CompilerVersion
  deriving DecidableEq, Repr, BEq

/-- Extract the four-component `CacheKeyInput` from a `CompileRequest`. -/
def requestKeyInput (H : HashFn) (req : CompileRequest) : CacheKeyInput where
  srcDigest := unitSrcDigest H req.graph req.modId
  ifaceDigest := transIfaceDigest H req.graph req.fuel req.modId
  targetAbi := req.targetAbi
  compilerVer := req.compilerVer

/-- Compute the content-addressed cache key for a `CompileRequest`. -/
def requestCacheKey (H : HashFn) (req : CompileRequest) : Digest :=
  computeCacheKey H (requestKeyInput H req)

/-- **End-to-End Transitive Interface Change Invalidation on Cache Keys**:
    Changing any transitively imported module's exported interface strictly invalidates
    the root module's `requestCacheKey`. -/
theorem transitive_path_iface_change_invalidates_cache_key
    {H : HashFn} (hcf : CollisionFree H)
    {r1 r2 : CompileRequest} {target : ModuleId} {k : Nat}
    (hmod : r1.modId = r2.modId)
    (hfuel : r1.fuel = r2.fuel)
    (hpath : SharedDepPath r1.graph r2.graph r1.modId target k)
    (hle : k ≤ r1.fuel)
    (hne : unitIfaceDigest H r1.graph target ≠ unitIfaceDigest H r2.graph target) :
    requestCacheKey H r1 ≠ requestCacheKey H r2 := by
  apply iface_change_invalidates_key hcf
  simp only [requestKeyInput]
  rw [← hmod, ← hfuel]
  exact transitive_path_iface_change_invalidates_transDigest hcf hpath hne r1.fuel hle

/-- Deterministic compiler soundness hypothesis: a pure compiler's emitted ZIR/object
    artifact is uniquely determined by the four content-addressed key inputs
    `(srcDigest, ifaceDigest, targetAbi, compilerVer)`. -/
def CompilerDeterministic (H : HashFn) (compile : CompileRequest → Artifact) : Prop :=
  ∀ r1 r2 : CompileRequest,
    requestKeyInput H r1 = requestKeyInput H r2 → compile r1 = compile r2

/-- Content-addressed artifact cache store mapping 256-bit keys to compiled artifacts. -/
abbrev CacheStore := List (Digest × Artifact)

/-- Lookup an artifact by content-addressed cache key. -/
def cacheLookup : CacheStore → Digest → Option Artifact
  | [], _ => none
  | (k, art) :: rest, q => if k = q then some art else cacheLookup rest q

/-- Insert a freshly compiled `(key, artifact)` pair into the cache store. -/
def cacheInsert (store : CacheStore) (k : Digest) (art : Artifact) : CacheStore :=
  (k, art) :: store

/-- Evict all entries matching a given key from the cache store. -/
def cacheEvict (store : CacheStore) (k : Digest) : CacheStore :=
  store.filter (fun entry => !(entry.1 == k))

/-- Prune the cache store with an arbitrary GC predicate (e.g., LRU / size cap). -/
def cachePrune (store : CacheStore) (keep : Digest × Artifact → Bool) : CacheStore :=
  store.filter keep

theorem cacheLookup_insert_same (store : CacheStore) (k : Digest) (art : Artifact) :
    cacheLookup (cacheInsert store k art) k = some art := by
  simp [cacheInsert, cacheLookup]

theorem cacheLookup_mem :
    ∀ {store : CacheStore} {k : Digest} {art : Artifact},
      cacheLookup store k = some art → (k, art) ∈ store
  | [], _, _, h => by simp [cacheLookup] at h
  | (k', a') :: rest, k, art, h => by
    simp only [cacheLookup] at h
    split at h
    · rename_i hk
      injection h with ha
      subst hk; subst ha
      exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (cacheLookup_mem h)

/-- **Cache Soundness Invariant (`CacheWellFormed`)**:
    Every `(k, art)` stored in the cache was legitimately produced by `compile req`
    for some request `req` whose content-addressed key equals `k`. -/
def CacheWellFormed (H : HashFn) (compile : CompileRequest → Artifact)
    (store : CacheStore) : Prop :=
  ∀ k art, (k, art) ∈ store → ∃ req : CompileRequest,
    requestCacheKey H req = k ∧ compile req = art

theorem cache_empty_wellFormed (H : HashFn) (compile : CompileRequest → Artifact) :
    CacheWellFormed H compile [] := by
  intro _ _ hmem
  cases hmem

theorem cache_insert_preserves_wellFormed {H : HashFn}
    {compile : CompileRequest → Artifact} {store : CacheStore}
    (hwf : CacheWellFormed H compile store) (req : CompileRequest) :
    CacheWellFormed H compile (cacheInsert store (requestCacheKey H req) (compile req)) := by
  intro k art hmem
  simp only [cacheInsert, List.mem_cons] at hmem
  cases hmem with
  | inl heq =>
    injection heq with hk ha
    exact ⟨req, hk.symm, ha.symm⟩
  | inr hrest =>
    exact hwf k art hrest

theorem cacheEvict_preserves_wellFormed {H : HashFn}
    {compile : CompileRequest → Artifact} {store : CacheStore}
    (hwf : CacheWellFormed H compile store) (kEvict : Digest) :
    CacheWellFormed H compile (cacheEvict store kEvict) := by
  intro k art hmem
  have hmem' := (List.mem_filter.mp hmem).1
  exact hwf k art hmem'

theorem cachePrune_preserves_wellFormed {H : HashFn}
    {compile : CompileRequest → Artifact} {store : CacheStore}
    (hwf : CacheWellFormed H compile store) (keep : Digest × Artifact → Bool) :
    CacheWellFormed H compile (cachePrune store keep) := by
  intro k art hmem
  have hmem' := (List.mem_filter.mp hmem).1
  exact hwf k art hmem'

/-- **MAIN THEOREM — Zero Stale Hits (`cache_hit_zero_stale`)**:
    Under a collision-free hash `H`, a deterministic compiler `compile`, and a
    well-formed content-addressed cache `store`, EVERY cache hit returns the EXACT
    artifact that a clean from-scratch compilation of `req` would produce.
    Zero stale hits are possible. -/
theorem cache_hit_zero_stale {H : HashFn}
    {compile : CompileRequest → Artifact} {store : CacheStore}
    (hcf : CollisionFree H)
    (hdet : CompilerDeterministic H compile)
    (hwf : CacheWellFormed H compile store)
    (req : CompileRequest) {art : Artifact}
    (hhit : cacheLookup store (requestCacheKey H req) = some art) :
    art = compile req := by
  have hmem := cacheLookup_mem hhit
  obtain ⟨req0, hkey0, hart0⟩ := hwf (requestCacheKey H req) art hmem
  have hinp : requestKeyInput H req0 = requestKeyInput H req :=
    computeCacheKey_injective hcf hkey0
  rw [← hart0]
  exact hdet req0 req hinp

/-- Incremental compilation step: consult the content-addressed cache first; on a hit,
    reuse the cached artifact without recompiling; on a miss, compile and insert. -/
def incrementalCompile (H : HashFn) (compile : CompileRequest → Artifact)
    (store : CacheStore) (req : CompileRequest) : Artifact × CacheStore :=
  let k := requestCacheKey H req
  match cacheLookup store k with
  | some art => (art, store)
  | none =>
    let art := compile req
    (art, cacheInsert store k art)

/-- **Incremental Compilation Exact Equivalence**:
    For any well-formed cache, `incrementalCompile` ALWAYS returns the exact artifact of
    a clean from-scratch build. -/
theorem incrementalCompile_exact_equiv {H : HashFn}
    {compile : CompileRequest → Artifact} {store : CacheStore}
    (hcf : CollisionFree H)
    (hdet : CompilerDeterministic H compile)
    (hwf : CacheWellFormed H compile store)
    (req : CompileRequest) :
    (incrementalCompile H compile store req).1 = compile req := by
  simp only [incrementalCompile]
  cases hlook : cacheLookup store (requestCacheKey H req) with
  | none => rfl
  | some art =>
    exact cache_hit_zero_stale hcf hdet hwf req hlook

/-- `incrementalCompile` preserves the `CacheWellFormed` invariant on every hit or miss. -/
theorem incrementalCompile_preserves_wellFormed {H : HashFn}
    {compile : CompileRequest → Artifact} {store : CacheStore}
    (hwf : CacheWellFormed H compile store) (req : CompileRequest) :
    CacheWellFormed H compile (incrementalCompile H compile store req).2 := by
  simp only [incrementalCompile]
  cases hlook : cacheLookup store (requestCacheKey H req) with
  | none =>
    exact cache_insert_preserves_wellFormed hwf req
  | some _ =>
    exact hwf

/-- **End-to-End Cutoff Hit Soundness**:
    If `req1` was compiled and cached, and `req2` edits ONLY private source bytes of
    dependencies (preserving `modId`, `fuel`, `targetAbi`, `compilerVer`, `m`'s own
    source bytes, and `IfaceTopologyEq`), then `req2` gets a guaranteed cache hit with
    the exact valid artifact! -/
theorem private_dep_edit_preserves_downstream_cache_hit {H : HashFn}
    {compile : CompileRequest → Artifact} {store : CacheStore}
    (hcf : CollisionFree H)
    (hdet : CompilerDeterministic H compile)
    (hwf : CacheWellFormed H compile store)
    {req1 req2 : CompileRequest}
    (hmod : req1.modId = req2.modId)
    (hfuel : req1.fuel = req2.fuel)
    (habi : req1.targetAbi = req2.targetAbi)
    (hver : req1.compilerVer = req2.compilerVer)
    (hsrc : unitSrcDigest H req1.graph req1.modId = unitSrcDigest H req2.graph req2.modId)
    (htopo : IfaceTopologyEq req1.graph req2.graph) :
    let store1 := (incrementalCompile H compile store req1).2
    cacheLookup store1 (requestCacheKey H req2) = some (compile req2) := by
  have hkeyEq : requestCacheKey H req1 = requestCacheKey H req2 := by
    simp only [requestCacheKey, computeCacheKey, requestKeyInput]
    have htrans : transIfaceDigest H req1.graph req1.fuel req1.modId =
                  transIfaceDigest H req2.graph req2.fuel req2.modId := by
      rw [← hmod, ← hfuel]
      exact transIfaceDigest_private_src_edit_invariant htopo req1.fuel req1.modId
    rw [hsrc, htrans, habi, hver]
  simp only [incrementalCompile]
  cases hlook : cacheLookup store (requestCacheKey H req1) with
  | none =>
    rw [← hkeyEq]
    rw [cacheLookup_insert_same]
    have hinp : requestKeyInput H req1 = requestKeyInput H req2 :=
      computeCacheKey_injective hcf hkeyEq
    rw [hdet req1 req2 hinp]
  | some art =>
    rw [← hkeyEq, hlook]
    have hart : art = compile req1 := cache_hit_zero_stale hcf hdet hwf req1 hlook
    have hinp : requestKeyInput H req1 = requestKeyInput H req2 :=
      computeCacheKey_injective hcf hkeyEq
    rw [hart, hdet req1 req2 hinp]

/-! ## 6. Multi-Step Incremental Build Sequence Soundness -/

/-- A build lifecycle action: compile a module, evict a key, or run GC pruning. -/
inductive BuildAction where
  | build (req : CompileRequest)
  | evict (k : Digest)
  | prune (keep : Digest × Artifact → Bool)

/-- Execute a sequence of build/evict/prune actions, recording `(request, returnedArtifact)`
    for every `build` action. -/
def runBuildSequence (H : HashFn) (compile : CompileRequest → Artifact) :
    CacheStore → List BuildAction → List (CompileRequest × Artifact) × CacheStore
  | store, [] => ([], store)
  | store, .build req :: rest =>
    let (art, store1) := incrementalCompile H compile store req
    let (outs, storeEnd) := runBuildSequence H compile store1 rest
    ((req, art) :: outs, storeEnd)
  | store, .evict k :: rest =>
    runBuildSequence H compile (cacheEvict store k) rest
  | store, .prune p :: rest =>
    runBuildSequence H compile (cachePrune store p) rest

/-- **Multi-Step Build Sequence Zero-Stale-Hit Theorem**:
    Across ANY arbitrary sequence of module builds, source/interface edits, target ABI
    switches, compiler upgrades, evictions, and GC prunes starting from a well-formed
    cache, EVERY build action returns the exact from-scratch artifact and preserves
    `CacheWellFormed`. -/
theorem buildSequence_zero_stale_hits {H : HashFn}
    {compile : CompileRequest → Artifact}
    (hcf : CollisionFree H)
    (hdet : CompilerDeterministic H compile) :
    ∀ (actions : List BuildAction) (store : CacheStore),
      CacheWellFormed H compile store →
      let res := runBuildSequence H compile store actions
      (∀ pair ∈ res.1, pair.2 = compile pair.1) ∧
      CacheWellFormed H compile res.2
  | [], store, hwf => by
    refine ⟨?_, hwf⟩
    intro _ hmem
    cases hmem
  | .build req :: rest, store, hwf => by
    have hwf1 := incrementalCompile_preserves_wellFormed hwf req
    have hart := incrementalCompile_exact_equiv hcf hdet hwf req
    have ih := buildSequence_zero_stale_hits hcf hdet rest
      (incrementalCompile H compile store req).2 hwf1
    simp only [runBuildSequence]
    refine ⟨?_, ih.2⟩
    intro pair hmem
    simp only [List.mem_cons] at hmem
    cases hmem with
    | inl heq =>
      subst heq
      exact hart
    | inr htail =>
      exact ih.1 pair htail
  | .evict k :: rest, store, hwf => by
    exact buildSequence_zero_stale_hits hcf hdet rest (cacheEvict store k)
      (cacheEvict_preserves_wellFormed hwf k)
  | .prune p :: rest, store, hwf => by
    exact buildSequence_zero_stale_hits hcf hdet rest (cachePrune store p)
      (cachePrune_preserves_wellFormed hwf p)

/-- Corollary starting from a fresh empty cache: every build in any action trace has zero
    stale hits. -/
theorem empty_cache_buildSequence_zero_stale_hits {H : HashFn}
    {compile : CompileRequest → Artifact}
    (hcf : CollisionFree H)
    (hdet : CompilerDeterministic H compile)
    (actions : List BuildAction) :
    ∀ pair ∈ (runBuildSequence H compile [] actions).1, pair.2 = compile pair.1 :=
  (buildSequence_zero_stale_hits hcf hdet actions [] (cache_empty_wellFormed H compile)).1

/-! ## 7. Concrete Executable 256-Bit BLAKE3-Style Mixer & Fixtures -/

/-- Single-lane polynomial accumulator (kernel-reducible under default `maxRecDepth`). -/
def lanePoly (mult addC : Nat) : List Nat → Nat
  | [] => 1
  | x :: xs => lanePoly mult addC xs * mult + x + addC

/-- Concrete 4-lane BLAKE3-IV-initialized content hash for executable witnesses. -/
def blake3Hash (xs : List Nat) : Digest :=
  let n := xs.length
  let w0 := (lanePoly 131 1 (n :: xs) + 0x6A09E667) % 4294967291
  let w1 := (lanePoly 137 3 (n :: xs) + 0xBB67AE85) % 4294967291
  let w2 := (lanePoly 149 7 (n :: xs) + 0x3C6EF372) % 4294967291
  let w3 := (lanePoly 157 11 (n :: xs) + 0xA54FF53A) % 4294967291
  ⟨w0, w1, w2, w3⟩

/-- Standard Linux x86_64 O2 ABI fixture. -/
def abiX64LinuxO2 : TargetAbi :=
  ⟨.x86_64, .linux, .sysv, 64, .o2⟩

/-- Linux x86_64 O3 ABI fixture. -/
def abiX64LinuxO3 : TargetAbi :=
  ⟨.x86_64, .linux, .sysv, 64, .o3⟩

/-- Linux aarch64 O2 ABI fixture. -/
def abiArm64LinuxO2 : TargetAbi :=
  ⟨.aarch64, .linux, .aapcs64, 64, .o2⟩

/-- Compiler v0.1.0, ZIR schema v1, stage2. -/
def cvV010S1 : CompilerVersion := ⟨0, 1, 0, 1, 2⟩

/-- Compiler v0.1.1, ZIR schema v1, stage2. -/
def cvV011S1 : CompilerVersion := ⟨0, 1, 1, 1, 2⟩

/-- Compiler v0.1.0, ZIR schema v2, stage2. -/
def cvV010S2 : CompilerVersion := ⟨0, 1, 0, 2, 2⟩

/-- Three-module chain `A (1) -> B (2) -> C (3)` baseline graph. -/
def graphBase : DepGraph :=
  [ (1, ⟨[10, 11], [100, 1], [2]⟩)
  , (2, ⟨[20, 21], [200, 1], [3]⟩)
  , (3, ⟨[30, 31], [300, 1], []⟩) ]

/-- Variant where module `A (1)` changes its own source bytes. -/
def graphEditSrcA : DepGraph :=
  [ (1, ⟨[10, 99], [100, 1], [2]⟩)
  , (2, ⟨[20, 21], [200, 1], [3]⟩)
  , (3, ⟨[30, 31], [300, 1], []⟩) ]

/-- Variant where transitive leaf `C (3)` changes its exported interface! -/
def graphEditIfaceC : DepGraph :=
  [ (1, ⟨[10, 11], [100, 1], [2]⟩)
  , (2, ⟨[20, 21], [200, 1], [3]⟩)
  , (3, ⟨[30, 31], [300, 2], []⟩) ]

/-- Variant where transitive leaf `C (3)` changes ONLY its private source body,
    leaving `exportedIface` unchanged (cutoff scenario). -/
def graphEditPrivateSrcC : DepGraph :=
  [ (1, ⟨[10, 11], [100, 1], [2]⟩)
  , (2, ⟨[20, 21], [200, 1], [3]⟩)
  , (3, ⟨[30, 77], [300, 1], []⟩) ]

def reqBase : CompileRequest := ⟨1, graphBase, 3, abiX64LinuxO2, cvV010S1⟩
def reqEditSrcA : CompileRequest := ⟨1, graphEditSrcA, 3, abiX64LinuxO2, cvV010S1⟩
def reqEditIfaceC : CompileRequest := ⟨1, graphEditIfaceC, 3, abiX64LinuxO2, cvV010S1⟩
def reqEditPrivC : CompileRequest := ⟨1, graphEditPrivateSrcC, 3, abiX64LinuxO2, cvV010S1⟩
def reqArm64 : CompileRequest := ⟨1, graphBase, 3, abiArm64LinuxO2, cvV010S1⟩
def reqOptO3 : CompileRequest := ⟨1, graphBase, 3, abiX64LinuxO3, cvV010S1⟩
def reqVerPatch : CompileRequest := ⟨1, graphBase, 3, abiX64LinuxO2, cvV011S1⟩
def reqVerSchema : CompileRequest := ⟨1, graphBase, 3, abiX64LinuxO2, cvV010S2⟩

/-- Concrete deterministic toy compiler deriving an `Artifact` directly from the
    four content-addressed key inputs. -/
def toyCompile (req : CompileRequest) : Artifact :=
  let k := requestCacheKey blake3Hash req
  ⟨k, [k.w0 % 256, k.w1 % 256, k.w2 % 256, k.w3 % 256]⟩

/-! ## 8. Concrete Executable `rfl`/`decide` Witnesses (6 Witnesses) -/

/-- **Witness 1 (`rfl`)**: Compiling `reqBase` twice hits the cache on the second build
    and returns the exact same artifact without mutating the store. -/
theorem witness_1_exact_cache_hit_same_inputs :
    let (_, store1) := incrementalCompile blake3Hash toyCompile [] reqBase
    let (art2, store2) := incrementalCompile blake3Hash toyCompile store1 reqBase
    art2 = toyCompile reqBase ∧ store2 = store1 := by
  exact ⟨rfl, rfl⟩

/-- **Witness 2 (`decide`)**: Editing module `A`'s source bytes produces a distinct
    cache key and forces a cache miss against the cached `reqBase` entry. -/
theorem witness_2_source_edit_cache_miss :
    let (_, store1) := incrementalCompile blake3Hash toyCompile [] reqBase
    requestCacheKey blake3Hash reqBase ≠ requestCacheKey blake3Hash reqEditSrcA ∧
    cacheLookup store1 (requestCacheKey blake3Hash reqEditSrcA) = none := by
  decide

/-- **Witness 3 (`decide`)**: In the 3-module chain `A -> B -> C`, editing leaf `C`'s
    exported interface strictly changes `A`'s transitive interface digest and cache key,
    preventing a stale hit on `A`. -/
theorem witness_3_transitive_import_iface_invalidation :
    let (_, store1) := incrementalCompile blake3Hash toyCompile [] reqBase
    transIfaceDigest blake3Hash graphBase 3 1 ≠
      transIfaceDigest blake3Hash graphEditIfaceC 3 1 ∧
    cacheLookup store1 (requestCacheKey blake3Hash reqEditIfaceC) = none := by
  decide

/-- **Witness 4 (`rfl`)**: In `A -> B -> C`, editing ONLY leaf `C`'s private source
    body keeps `A`'s transitive interface digest and cache key identical, yielding an
    exact cutoff cache hit! -/
theorem witness_4_private_impl_edit_cutoff_hit :
    let (_, store1) := incrementalCompile blake3Hash toyCompile [] reqBase
    transIfaceDigest blake3Hash graphBase 3 1 =
      transIfaceDigest blake3Hash graphEditPrivateSrcC 3 1 ∧
    cacheLookup store1 (requestCacheKey blake3Hash reqEditPrivC) =
      some (toyCompile reqEditPrivC) := by
  exact ⟨rfl, rfl⟩

/-- **Witness 5 (`decide`)**: Switching target architecture (`x86_64` -> `aarch64`) or
    optimization level (`O2` -> `O3`) yields pairwise distinct cache keys. -/
theorem witness_5_target_abi_and_opt_separation :
    requestCacheKey blake3Hash reqBase ≠ requestCacheKey blake3Hash reqArm64 ∧
    requestCacheKey blake3Hash reqBase ≠ requestCacheKey blake3Hash reqOptO3 ∧
    requestCacheKey blake3Hash reqArm64 ≠ requestCacheKey blake3Hash reqOptO3 := by
  decide

/-- **Witness 6 (`decide`)**: Upgrading compiler patch version (`0.1.0` -> `0.1.1`) or
    ZIR schema version (`1` -> `2`) yields pairwise distinct cache keys. -/
theorem witness_6_compiler_version_and_schema_separation :
    requestCacheKey blake3Hash reqBase ≠ requestCacheKey blake3Hash reqVerPatch ∧
    requestCacheKey blake3Hash reqBase ≠ requestCacheKey blake3Hash reqVerSchema ∧
    requestCacheKey blake3Hash reqVerPatch ≠ requestCacheKey blake3Hash reqVerSchema := by
  decide

/-! ## 9. Negative-Control Refutation Theorems (`¬ ...`, 5 Buggy Cache Key Variants) -/

/-- Buggy key 1: omits `srcDigest` (hashes only iface + ABI + compiler version). -/
def buggyKeyNoSrc (req : CompileRequest) : Digest :=
  blake3Hash (
    frameChunk 20 (encodeDigest (transIfaceDigest blake3Hash req.graph req.fuel req.modId)) ++
    frameChunk 30 (encodeTargetAbi req.targetAbi) ++
    frameChunk 40 (encodeCompilerVersion req.compilerVer))

/-- Buggy key 2: omits `ifaceDigest` (hashes only source + ABI + compiler version). -/
def buggyKeyNoIface (req : CompileRequest) : Digest :=
  blake3Hash (
    frameChunk 10 (encodeDigest (unitSrcDigest blake3Hash req.graph req.modId)) ++
    frameChunk 30 (encodeTargetAbi req.targetAbi) ++
    frameChunk 40 (encodeCompilerVersion req.compilerVer))

/-- Buggy key 3: hashes only *direct* (1-hop) import interfaces instead of transitive
    interfaces (depth `fuel = 1` ignores `B -> C`). -/
def buggyDirectOnlyIfaceDigest (g : DepGraph) (m : ModuleId) : Digest :=
  match lookupUnit g m with
  | none => blake3Hash (frameChunk 0x54524E02 [m])
  | some u =>
    let entries := u.imports.map (fun dep =>
      (dep, unitIfaceDigest blake3Hash g dep, Digest.zero))
    blake3Hash (frameChunk 0x54524E01 (u.imports.length :: encodeImportEntries entries))

def buggyKeyDirectOnlyIface (req : CompileRequest) : Digest :=
  blake3Hash (
    frameChunk 10 (encodeDigest (unitSrcDigest blake3Hash req.graph req.modId)) ++
    frameChunk 20 (encodeDigest (buggyDirectOnlyIfaceDigest req.graph req.modId)) ++
    frameChunk 30 (encodeTargetAbi req.targetAbi) ++
    frameChunk 40 (encodeCompilerVersion req.compilerVer))

/-- Buggy key 4: omits `targetAbi` (hashes only source + iface + compiler version). -/
def buggyKeyNoAbi (req : CompileRequest) : Digest :=
  blake3Hash (
    frameChunk 10 (encodeDigest (unitSrcDigest blake3Hash req.graph req.modId)) ++
    frameChunk 20 (encodeDigest (transIfaceDigest blake3Hash req.graph req.fuel req.modId)) ++
    frameChunk 40 (encodeCompilerVersion req.compilerVer))

/-- Buggy key 5: omits `compilerVer` (hashes only source + iface + target ABI). -/
def buggyKeyNoCompilerVer (req : CompileRequest) : Digest :=
  blake3Hash (
    frameChunk 10 (encodeDigest (unitSrcDigest blake3Hash req.graph req.modId)) ++
    frameChunk 20 (encodeDigest (transIfaceDigest blake3Hash req.graph req.fuel req.modId)) ++
    frameChunk 30 (encodeTargetAbi req.targetAbi))

/-- Zero-stale-hit property parameterized by an arbitrary key function `keyFn`. -/
def ZeroStaleHitsFor (keyFn : CompileRequest → Digest)
    (compile : CompileRequest → Artifact) : Prop :=
  ∀ r1 r2 : CompileRequest, keyFn r1 = keyFn r2 → compile r1 = compile r2

/-- **Negative Control 1 (`¬ ...`)**:
    Omitting `srcDigest` from the cache key violates zero-stale-hit soundness:
    editing module `A`'s source collides with `reqBase` and serves a stale artifact! -/
theorem neg_ctrl_1_missing_source_digest_stale_hit :
    ¬ ZeroStaleHitsFor buggyKeyNoSrc toyCompile := by
  intro h
  have hkey : buggyKeyNoSrc reqBase = buggyKeyNoSrc reqEditSrcA := rfl
  have hart : toyCompile reqBase = toyCompile reqEditSrcA := h reqBase reqEditSrcA hkey
  have hne : toyCompile reqBase ≠ toyCompile reqEditSrcA := by decide
  exact hne hart

/-- **Negative Control 2 (`¬ ...`)**:
    Omitting `ifaceDigest` from the cache key violates zero-stale-hit soundness:
    changing imported interface `C` collides with `reqBase` and serves a stale artifact! -/
theorem neg_ctrl_2_missing_iface_digest_stale_hit :
    ¬ ZeroStaleHitsFor buggyKeyNoIface toyCompile := by
  intro h
  have hkey : buggyKeyNoIface reqBase = buggyKeyNoIface reqEditIfaceC := rfl
  have hart : toyCompile reqBase = toyCompile reqEditIfaceC := h reqBase reqEditIfaceC hkey
  have hne : toyCompile reqBase ≠ toyCompile reqEditIfaceC := by decide
  exact hne hart

/-- **Negative Control 3 (`¬ ...`)**:
    Hashing only *direct* (1-hop) import interfaces misses transitive (2-hop `A -> B -> C`)
    interface changes, serving a stale artifact for `A` when `C`'s interface changes! -/
theorem neg_ctrl_3_direct_only_iface_misses_transitive_change :
    ¬ ZeroStaleHitsFor buggyKeyDirectOnlyIface toyCompile := by
  intro h
  have hkey : buggyKeyDirectOnlyIface reqBase = buggyKeyDirectOnlyIface reqEditIfaceC := rfl
  have hart : toyCompile reqBase = toyCompile reqEditIfaceC := h reqBase reqEditIfaceC hkey
  have hne : toyCompile reqBase ≠ toyCompile reqEditIfaceC := by decide
  exact hne hart

/-- **Negative Control 4 (`¬ ...`)**:
    Omitting `targetAbi` from the cache key violates zero-stale-hit soundness:
    an `aarch64` build collides with a cached `x86_64` object and serves wrong-arch code! -/
theorem neg_ctrl_4_missing_target_abi_stale_hit :
    ¬ ZeroStaleHitsFor buggyKeyNoAbi toyCompile := by
  intro h
  have hkey : buggyKeyNoAbi reqBase = buggyKeyNoAbi reqArm64 := rfl
  have hart : toyCompile reqBase = toyCompile reqArm64 := h reqBase reqArm64 hkey
  have hne : toyCompile reqBase ≠ toyCompile reqArm64 := by decide
  exact hne hart

/-- **Negative Control 5 (`¬ ...`)**:
    Omitting `compilerVer` from the cache key violates zero-stale-hit soundness:
    a ZIR schema upgrade (`v1 -> v2`) collides with the old cache entry and serves stale ZIR! -/
theorem neg_ctrl_5_missing_compiler_version_stale_hit :
    ¬ ZeroStaleHitsFor buggyKeyNoCompilerVer toyCompile := by
  intro h
  have hkey : buggyKeyNoCompilerVer reqBase = buggyKeyNoCompilerVer reqVerSchema := rfl
  have hart : toyCompile reqBase = toyCompile reqVerSchema := h reqBase reqVerSchema hkey
  have hne : toyCompile reqBase ≠ toyCompile reqVerSchema := by decide
  exact hne hart

end IncrementalZirCacheContentHashSound
