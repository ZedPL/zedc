/-
  Wave w90 — Autonomous Zero-Trust Lean 4.36 Formal Soundness Proof (`w90_lean_03_r2_seed_verify`)
  Repository: ZedPL/zedc
  Module: verify/lean/ImmutableBootstrapSeedSha256GateSound.lean

  CODEX_AUDIT R2: Immutable Pinned Bootstrap Seed SHA-256 Verification Before Execution Soundness.
  Formally proves that the bootstrap seed execution gate requires exact canonical 64-character
  hex SHA-256 digest equality against an immutable pinned manifest before any `chmod +x` or
  execution, fails closed on digest mismatch, missing pinned digest, malformed digest, floating
  `--allow-latest`, missing binary, or pre-verification executable permissions, enforces
  content-addressed identity caching and `zed.bootstrap.seed.v1` provenance integrity, and
  guarantees unique payload authorization under cryptographic collision resistance.

  Zero external dependencies (pure Lean 4 `Init` only; zero `sorry`, `admit`, `axiom`,
  `unsafe`, `implemented_by`, `partial`, or `native_decide`).

  Verify:
    lean --trust=0 -DwarningAsError=true verify/lean/ImmutableBootstrapSeedSha256GateSound.lean
-/

namespace ZedVerify.ImmutableBootstrapSeedSha256GateSound

/-! ## Section 1: Host Targets, Canonical SHA-256 Hex Normalization, and Payload Types -/

/-- Supported host target identifiers for sealed ZedC bootstrap releases. -/
inductive HostTarget where
  | x86_64Linux
  | aarch64Linux
  | x86_64Macos
  | aarch64Macos
  | x86_64Windows
  | aarch64Windows
  deriving DecidableEq, Repr

/-- File permission staging state for a candidate bootstrap binary on disk. -/
inductive FileMode where
  /-- Non-executable private staging file (`chmod 0600`) prior to digest verification. -/
  | mode0600
  /-- Executable binary (`chmod 0755`) permitted only after SHA-256 verification succeeds. -/
  | mode0755
  deriving DecidableEq, Repr

/-- Raw binary payload model for kernel-decidable executable verification witnesses. -/
abbrev BytePayload := List Nat

/-- Returns `true` iff `c` is an ASCII hexadecimal digit (`0-9`, `a-f`, or `A-F`). -/
def isHexChar (c : Char) : Bool :=
  ('0' ≤ c && c ≤ '9') || ('a' ≤ c && c ≤ 'f') || ('A' ≤ c && c ≤ 'F')

/-- Returns `true` iff `c` is a canonical lowercase ASCII hexadecimal digit (`0-9` or `a-f`). -/
def isLowerHexChar (c : Char) : Bool :=
  ('0' ≤ c && c ≤ '9') || ('a' ≤ c && c ≤ 'f')

/-- Converts ASCII uppercase hex letters `'A'..'F'` to `'a'..'f'`, leaving other chars unchanged. -/
def asciiHexToLower (c : Char) : Char :=
  match c with
  | 'A' => 'a'
  | 'B' => 'b'
  | 'C' => 'c'
  | 'D' => 'd'
  | 'E' => 'e'
  | 'F' => 'f'
  | _ => c

/-- Normalizes all ASCII uppercase hex characters in a string to lowercase. -/
def normalizeHexString (s : String) : String :=
  String.ofList (s.toList.map asciiHexToLower)

/-- Validates that `s` is exactly 64 ASCII hexadecimal characters (256-bit SHA-256 digest). -/
def isValidSha256Hex (s : String) : Bool :=
  s.length == 64 && s.toList.all isHexChar

/-- Validates that `s` is a canonical 64-character lowercase SHA-256 hexadecimal digest. -/
def isCanonicalSha256Hex (s : String) : Bool :=
  s.length == 64 && s.toList.all isLowerHexChar

/-- Validates and normalizes a raw SHA-256 hex string to canonical lowercase; fails closed (`none`). -/
def normalizeSha256Hex (s : String) : Option String :=
  if isValidSha256Hex s then
    some (normalizeHexString s)
  else
    none

/-! ## Section 2: Immutable Pinned Manifest and Content-Addressed Cache Identity -/

/-- A single pinned bootstrap release digest entry `(tag, target) ↦ sha256`. -/
structure PinnedEntry where
  tag : String
  target : HostTarget
  digestHex : String
  deriving DecidableEq, Repr

/-- Immutable manifest mapping `(releaseTag, hostTarget)` pairs to pinned SHA-256 digests. -/
abbrev PinnedManifest := List PinnedEntry

/-- Canonical content-addressed cache key (`dist/bootstrap/by-identity/<tag>/<host>/<sha256>`). -/
structure CacheKey where
  tag : String
  target : HostTarget
  verifiedDigest : String
  deriving DecidableEq, Repr

/-- Looks up `(tag, target)` in `manifest` and returns its normalized canonical SHA-256 digest,
    failing closed (`none`) if no entry exists or the pinned digest is malformed. -/
def lookupPinned (manifest : PinnedManifest) (tag : String) (target : HostTarget) : Option String :=
  match manifest with
  | [] => none
  | e :: rest =>
    if e.tag == tag && e.target == target then
      normalizeSha256Hex e.digestHex
    else
      lookupPinned rest tag target

/-- Predicate asserting every entry in a manifest has a valid 64-character hex digest. -/
def ManifestWellFormed (manifest : PinnedManifest) : Prop :=
  ∀ e ∈ manifest, isValidSha256Hex e.digestHex = true

/-- Predicate asserting a manifest is immutable across two build phases. -/
def ManifestImmutable (m0 m1 : PinnedManifest) : Prop :=
  m0 = m1

/-- Official `v0.9.0` pinned bootstrap manifest from `scripts/build_pure_zed_release.sh`. -/
def zedV090PinnedManifest : PinnedManifest :=
  [ { tag := "v0.9.0", target := .x86_64Linux
      digestHex := "c6e2fe4a0c2be3b0300652653b7dd4cb5a8204857aef3591bbd20670b2797164" }
  , { tag := "v0.9.0", target := .aarch64Linux
      digestHex := "6126c2371925511dcabc5aa10b7e30d248017a6a97815222ff7037327ede14de" }
  , { tag := "v0.9.0", target := .x86_64Macos
      digestHex := "1d33270c222d18fc2340db6d6f6404ecfa3918b310fc1a54672ae37cfcce2e2e" }
  , { tag := "v0.9.0", target := .aarch64Macos
      digestHex := "8f733aa7fa909dacd48fea2ca631bce135a4cca8805e644078a8f6f5359ba79e" }
  , { tag := "v0.9.0", target := .x86_64Windows
      digestHex := "8144b2efd0c16fa5360e3d2812abcac6e8a7d7068e2e8a2342e0b84857dbf81a" }
  , { tag := "v0.9.0", target := .aarch64Windows
      digestHex := "b0cceb77ff777d8d91c76551953b4c2870e1f431364be9dd9322e8dc90a22dd0" }
  ]

/-! ## Section 3: Candidate Seed Artifact, Fail-Closed Gate, and Execution Lifecycle -/

/-- A candidate bootstrap seed binary staged on disk prior to verification. -/
structure SeedFile where
  existsOnDisk : Bool
  mode : FileMode
  payload : BytePayload
  deriving DecidableEq, Repr

/-- Explicit fail-closed rejection reasons returned by the R2 verification gate. -/
inductive GateRejectReason where
  | mutableLatestForbidden
  | missingFile
  | alreadyExecutableBeforeVerify
  | missingPinnedDigest
  | invalidActualDigest
  | digestMismatch (expected actual : String)
  deriving DecidableEq, Repr

/-- Outcome of the CODEX_AUDIT R2 pre-execution bootstrap seed verification gate. -/
inductive GateDecision where
  | allow (verifiedDigest : String) (cacheKey : CacheKey)
  | deny (reason : GateRejectReason)
  deriving DecidableEq, Repr

/-- CODEX_AUDIT R2 fail-closed bootstrap seed SHA-256 verification gate.
    Executed strictly before `chmod 0755` or process invocation. -/
def verifyBeforeExecGate
    (manifest : PinnedManifest)
    (tag : String)
    (allowLatest : Bool)
    (target : HostTarget)
    (seed : SeedFile)
    (hashFn : BytePayload → String) : GateDecision :=
  if allowLatest then
    .deny .mutableLatestForbidden
  else if !seed.existsOnDisk then
    .deny .missingFile
  else if seed.mode != .mode0600 then
    .deny .alreadyExecutableBeforeVerify
  else
    match lookupPinned manifest tag target with
    | none => .deny .missingPinnedDigest
    | some expected =>
      match normalizeSha256Hex (hashFn seed.payload) with
      | none => .deny .invalidActualDigest
      | some actual =>
        if actual == expected then
          .allow expected { tag := tag, target := target, verifiedDigest := expected }
        else
          .deny (.digestMismatch expected actual)

/-- Execution authorization predicate: holds iff the fail-closed R2 gate allows execution. -/
def CanExecute
    (manifest : PinnedManifest)
    (tag : String)
    (allowLatest : Bool)
    (target : HostTarget)
    (seed : SeedFile)
    (hashFn : BytePayload → String) : Prop :=
  ∃ (d : String) (k : CacheKey),
    verifyBeforeExecGate manifest tag allowLatest target seed hashFn = .allow d k

/-- Provenance record (`zed.bootstrap.seed.v1`) emitted when a verified seed is executed. -/
structure ProvenanceRecord where
  schema : String
  tag : String
  target : HostTarget
  seedSha256 : String
  seedSha256Verified : Bool
  cacheKey : CacheKey
  deriving DecidableEq, Repr

/-- Runs the R2 verification gate and emits a verified provenance record iff allowed. -/
def stageAndExecute
    (manifest : PinnedManifest)
    (tag : String)
    (allowLatest : Bool)
    (target : HostTarget)
    (seed : SeedFile)
    (hashFn : BytePayload → String) : Option ProvenanceRecord :=
  match verifyBeforeExecGate manifest tag allowLatest target seed hashFn with
  | .allow d k =>
    some
      { schema := "zed.bootstrap.seed.v1"
      , tag := tag
      , target := target
      , seedSha256 := d
      , seedSha256Verified := true
      , cacheKey := k
      }
  | .deny _ => none

/-- Cryptographic collision resistance of `hashFn` after canonical hex normalization. -/
def CollisionResistant (hashFn : BytePayload → String) : Prop :=
  ∀ (p1 p2 : BytePayload) (d : String),
    normalizeSha256Hex (hashFn p1) = some d →
    normalizeSha256Hex (hashFn p2) = some d →
    p1 = p2

/-- Operational lifecycle phases for staging, verifying, promoting permissions, and executing. -/
inductive LifecyclePhase where
  | staged0600 (seed : SeedFile)
  | verified (seed : SeedFile) (digest : String) (key : CacheKey)
  | chmod0755 (seed : SeedFile) (digest : String) (key : CacheKey)
  | executed (digest : String) (prov : ProvenanceRecord)
  deriving DecidableEq, Repr

/-- Single-step operational transition relation enforcing verify-before-chmod-before-exec. -/
inductive BootstrapStep
    (manifest : PinnedManifest)
    (tag : String)
    (allowLatest : Bool)
    (target : HostTarget)
    (hashFn : BytePayload → String) : LifecyclePhase → LifecyclePhase → Prop where
  | verify (seed : SeedFile) (d : String) (k : CacheKey) :
      verifyBeforeExecGate manifest tag allowLatest target seed hashFn = .allow d k →
      BootstrapStep manifest tag allowLatest target hashFn
        (.staged0600 seed) (.verified seed d k)
  | promoteChmod (seed : SeedFile) (d : String) (k : CacheKey) :
      BootstrapStep manifest tag allowLatest target hashFn
        (.verified seed d k)
        (.chmod0755 { seed with mode := .mode0755 } d k)
  | execVerified (seed : SeedFile) (d : String) (k : CacheKey) :
      seed.mode = .mode0755 →
      BootstrapStep manifest tag allowLatest target hashFn
        (.chmod0755 seed d k)
        (.executed d
          { schema := "zed.bootstrap.seed.v1"
          , tag := tag
          , target := target
          , seedSha256 := d
          , seedSha256Verified := true
          , cacheKey := k
          })

/-- Multi-step reflexive-transitive closure of `BootstrapStep`. -/
inductive BootstrapSteps
    (manifest : PinnedManifest)
    (tag : String)
    (allowLatest : Bool)
    (target : HostTarget)
    (hashFn : BytePayload → String) : LifecyclePhase → LifecyclePhase → Prop where
  | refl (s : LifecyclePhase) :
      BootstrapSteps manifest tag allowLatest target hashFn s s
  | step {s1 s2 s3 : LifecyclePhase} :
      BootstrapStep manifest tag allowLatest target hashFn s1 s2 →
      BootstrapSteps manifest tag allowLatest target hashFn s2 s3 →
      BootstrapSteps manifest tag allowLatest target hashFn s1 s3

/-! ## Section 4: Hex Normalization and Manifest Lookup Soundness Lemmas -/

/-- Theorem 1: `asciiHexToLower` is idempotent on all characters. -/
theorem asciiHexToLower_idempotent (c : Char) :
    asciiHexToLower (asciiHexToLower c) = asciiHexToLower c := by
  by_cases hA : c = 'A'; · subst hA; rfl
  by_cases hB : c = 'B'; · subst hB; rfl
  by_cases hC : c = 'C'; · subst hC; rfl
  by_cases hD : c = 'D'; · subst hD; rfl
  by_cases hE : c = 'E'; · subst hE; rfl
  by_cases hF : c = 'F'; · subst hF; rfl
  simp [asciiHexToLower]

/-- Theorem 2: Lowercasing any valid hex character produces a canonical lowercase hex character. -/
theorem isLowerHexChar_of_isHexChar (c : Char) (h : isHexChar c = true) :
    isLowerHexChar (asciiHexToLower c) = true := by
  by_cases hA : c = 'A'; · subst hA; decide
  by_cases hB : c = 'B'; · subst hB; decide
  by_cases hC : c = 'C'; · subst hC; decide
  by_cases hD : c = 'D'; · subst hD; decide
  by_cases hE : c = 'E'; · subst hE; decide
  by_cases hF : c = 'F'; · subst hF; decide
  have hId : asciiHexToLower c = c := by
    simp [asciiHexToLower]
  rw [hId]
  unfold isHexChar at h
  unfold isLowerHexChar
  simp only [Bool.or_eq_true] at h ⊢
  rcases h with hLow | hUp
  · exact hLow
  · exfalso
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hUp
    have hc1 : 65 ≤ c.val.toNat := hUp.1
    have hc2 : c.val.toNat ≤ 70 := hUp.2
    have hVal : c.val.toNat = 65 ∨ c.val.toNat = 66 ∨ c.val.toNat = 67 ∨
        c.val.toNat = 68 ∨ c.val.toNat = 69 ∨ c.val.toNat = 70 := by omega
    rcases hVal with h65 | h66 | h67 | h68 | h69 | h70
    · exact hA (Char.ext (UInt32.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h65)))
    · exact hB (Char.ext (UInt32.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h66)))
    · exact hC (Char.ext (UInt32.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h67)))
    · exact hD (Char.ext (UInt32.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h68)))
    · exact hE (Char.ext (UInt32.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h69)))
    · exact hF (Char.ext (UInt32.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h70)))

/-- Theorem 3: Every canonical lowercase hex character is a valid hex character. -/
theorem isHexChar_of_isLowerHexChar (c : Char) (h : isLowerHexChar c = true) :
    isHexChar c = true := by
  unfold isHexChar isLowerHexChar at *
  simp [h]

/-- Theorem 4: `asciiHexToLower` is the identity on canonical lowercase hex characters. -/
theorem asciiHexToLower_of_isLowerHexChar (c : Char) (h : isLowerHexChar c = true) :
    asciiHexToLower c = c := by
  unfold asciiHexToLower
  split <;> try rfl
  all_goals
    subst_vars
    simp [isLowerHexChar] at h

/-- Theorem 5: `normalizeHexString` preserves string length. -/
theorem normalizeHexString_length (s : String) :
    (normalizeHexString s).length = s.length := by
  unfold normalizeHexString
  simp [String.length_toList]

/-- Theorem 6: `normalizeHexString` is idempotent on all strings. -/
theorem normalizeHexString_idempotent (s : String) :
    normalizeHexString (normalizeHexString s) = normalizeHexString s := by
  unfold normalizeHexString
  simp only [String.toList_ofList, List.map_map]
  congr 1
  apply List.map_congr_left
  intro c _
  exact asciiHexToLower_idempotent c

/-- Theorem 7: `normalizeSha256Hex` succeeds iff `isValidSha256Hex` holds, producing canonical lowercase hex. -/
theorem normalizeSha256Hex_some_iff (s d : String) :
    normalizeSha256Hex s = some d ↔ isValidSha256Hex s = true ∧ d = normalizeHexString s := by
  unfold normalizeSha256Hex
  cases h : isValidSha256Hex s <;> simp [eq_comm]

/-- Theorem 8: Any digest returned by `normalizeSha256Hex` is a canonical 64-char lowercase hex string. -/
theorem normalizeSha256Hex_isCanonical (s d : String) (h : normalizeSha256Hex s = some d) :
    isCanonicalSha256Hex d = true := by
  rw [normalizeSha256Hex_some_iff] at h
  rcases h with ⟨hValid, rfl⟩
  unfold isValidSha256Hex at hValid
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hValid
  rcases hValid with ⟨hLen, hAll⟩
  unfold isCanonicalSha256Hex
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true]
  refine ⟨?_, ?_⟩
  · rw [normalizeHexString_length, hLen]
  · intro c hc
    unfold normalizeHexString at hc
    rw [String.toList_ofList, List.mem_map] at hc
    rcases hc with ⟨c0, hc0, rfl⟩
    exact isLowerHexChar_of_isHexChar c0 (hAll c0 hc0)

/-- Theorem 9: `normalizeSha256Hex` is idempotent on accepted digests. -/
theorem normalizeSha256Hex_idempotent (s d : String) (h : normalizeSha256Hex s = some d) :
    normalizeSha256Hex d = some d := by
  have hCanon := normalizeSha256Hex_isCanonical s d h
  unfold isCanonicalSha256Hex at hCanon
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hCanon
  rcases hCanon with ⟨hLen, hAll⟩
  rw [normalizeSha256Hex_some_iff]
  refine ⟨?_, ?_⟩
  · unfold isValidSha256Hex
    simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true]
    exact ⟨hLen, fun c hc => isHexChar_of_isLowerHexChar c (hAll c hc)⟩
  · unfold normalizeHexString
    have hMap : d.toList.map asciiHexToLower = d.toList := by
      calc
        d.toList.map asciiHexToLower = d.toList.map id := by
          apply List.map_congr_left
          intro c hc
          exact asciiHexToLower_of_isLowerHexChar c (hAll c hc)
        _ = d.toList := List.map_id _
    rw [hMap, String.ofList_toList]

/-- Theorem 10: `normalizeSha256Hex` fails closed on the empty string. -/
theorem normalizeSha256Hex_empty_none : normalizeSha256Hex "" = none := by
  rfl

/-- Theorem 11: `normalizeSha256Hex` fails closed whenever the input length is not 64. -/
theorem normalizeSha256Hex_wrong_length_none (s : String) (hLen : s.length ≠ 64) :
    normalizeSha256Hex s = none := by
  unfold normalizeSha256Hex isValidSha256Hex
  have hBeq : (s.length == 64) = false := beq_false_of_ne hLen
  simp [hBeq]

/-- Theorem 12: Every digest returned by `lookupPinned` is a canonical 64-character lowercase SHA-256 hex digest. -/
theorem lookupPinned_isCanonical
    (manifest : PinnedManifest) (tag : String) (target : HostTarget) (d : String)
    (h : lookupPinned manifest tag target = some d) :
    isCanonicalSha256Hex d = true := by
  induction manifest with
  | nil => simp [lookupPinned] at h
  | cons e rest ih =>
    unfold lookupPinned at h
    split at h
    · exact normalizeSha256Hex_isCanonical e.digestHex d h
    · exact ih h

/-- Theorem 13: Looking up any `(tag, target)` in an empty manifest always fails closed (`none`). -/
theorem lookupPinned_empty_none (tag : String) (target : HostTarget) :
    lookupPinned [] tag target = none := by
  rfl

/-- Theorem 14: If no entry in `manifest` matches `(tag, target)`, `lookupPinned` returns `none`. -/
theorem lookupPinned_no_entry_none
    (manifest : PinnedManifest) (tag : String) (target : HostTarget)
    (hNone : ∀ e ∈ manifest, ¬ (e.tag = tag ∧ e.target = target)) :
    lookupPinned manifest tag target = none := by
  induction manifest with
  | nil => rfl
  | cons e rest ih =>
    unfold lookupPinned
    have hHead : ¬ (e.tag = tag ∧ e.target = target) := hNone e (List.mem_cons_self)
    have hCond : (e.tag == tag && e.target == target) = false := by
      cases h1 : (e.tag == tag) <;> cases h2 : (e.target == target)
      · rfl
      · rfl
      · rfl
      · exfalso
        exact hHead ⟨eq_of_beq h1, eq_of_beq h2⟩
    simp [hCond]
    exact ih (fun e' he' => hNone e' (List.mem_cons_of_mem e he'))

/-! ## Section 5: Core CODEX_AUDIT R2 Pre-Execution Verification Soundness Theorems -/

/-- Theorem 15: Gate authorization forbids floating `--allow-latest`. -/
theorem verifyGate_allow_implies_not_allowLatest
    (manifest : PinnedManifest) (tag : String) (allowLatest : Bool)
    (target : HostTarget) (seed : SeedFile) (hashFn : BytePayload → String)
    (d : String) (k : CacheKey)
    (h : verifyBeforeExecGate manifest tag allowLatest target seed hashFn = .allow d k) :
    allowLatest = false := by
  cases allowLatest
  · rfl
  · simp [verifyBeforeExecGate] at h

/-- Theorem 16: Gate authorization requires the bootstrap seed file to exist on disk. -/
theorem verifyGate_allow_implies_existsOnDisk
    (manifest : PinnedManifest) (tag : String) (allowLatest : Bool)
    (target : HostTarget) (seed : SeedFile) (hashFn : BytePayload → String)
    (d : String) (k : CacheKey)
    (h : verifyBeforeExecGate manifest tag allowLatest target seed hashFn = .allow d k) :
    seed.existsOnDisk = true := by
  have hLat := verifyGate_allow_implies_not_allowLatest manifest tag allowLatest target seed hashFn d k h
  subst hLat
  cases hEx : seed.existsOnDisk
  · simp [verifyBeforeExecGate, hEx] at h
  · rfl

/-- Theorem 17: Gate authorization requires the candidate binary to be staged non-executable (`mode0600`)
    prior to SHA-256 verification. -/
theorem verifyGate_allow_implies_mode0600
    (manifest : PinnedManifest) (tag : String) (allowLatest : Bool)
    (target : HostTarget) (seed : SeedFile) (hashFn : BytePayload → String)
    (d : String) (k : CacheKey)
    (h : verifyBeforeExecGate manifest tag allowLatest target seed hashFn = .allow d k) :
    seed.mode = .mode0600 := by
  have hLat := verifyGate_allow_implies_not_allowLatest manifest tag allowLatest target seed hashFn d k h
  have hEx := verifyGate_allow_implies_existsOnDisk manifest tag allowLatest target seed hashFn d k h
  subst hLat
  cases hMode : seed.mode
  · rfl
  · simp [verifyBeforeExecGate, hEx, hMode] at h

/-- Theorem 18 (Core R2 Soundness — Pinned Digest Equality):
    Any execution authorized by `verifyBeforeExecGate` requires BOTH:
    (1) an immutable pinned manifest digest `some d`, AND
    (2) the actual seed's normalized SHA-256 digest equals `some d`, AND
    (3) the returned content-addressed cache key is bound to `(tag, target, d)`. -/
theorem verifyGate_allow_implies_digest_eq_pinned
    (manifest : PinnedManifest) (tag : String) (allowLatest : Bool)
    (target : HostTarget) (seed : SeedFile) (hashFn : BytePayload → String)
    (d : String) (k : CacheKey)
    (h : verifyBeforeExecGate manifest tag allowLatest target seed hashFn = .allow d k) :
    lookupPinned manifest tag target = some d ∧
    normalizeSha256Hex (hashFn seed.payload) = some d ∧
    k = { tag := tag, target := target, verifiedDigest := d } := by
  have hLat := verifyGate_allow_implies_not_allowLatest manifest tag allowLatest target seed hashFn d k h
  have hEx := verifyGate_allow_implies_existsOnDisk manifest tag allowLatest target seed hashFn d k h
  have hMode := verifyGate_allow_implies_mode0600 manifest tag allowLatest target seed hashFn d k h
  subst hLat
  simp only [verifyBeforeExecGate, hEx, hMode, Bool.false_eq_true, ↓reduceIte,
    Bool.not_true, bne_self_eq_false] at h
  cases hPin : lookupPinned manifest tag target with
  | none => simp [hPin] at h
  | some expected =>
    simp only [hPin] at h
    cases hAct : normalizeSha256Hex (hashFn seed.payload) with
    | none => simp [hAct] at h
    | some actual =>
      simp only [hAct] at h
      cases hEq : (actual == expected)
      · simp [hEq] at h
      · simp only [hEq, ↓reduceIte, GateDecision.allow.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        have hActEq : actual = expected := eq_of_beq hEq
        subst hActEq
        exact ⟨rfl, rfl, rfl⟩

/-- Theorem 19 (Core R2 Soundness — Execution Predicate Implies Digest Equality):
    `CanExecute` strictly entails that the pinned manifest has a canonical digest `d`
    matching the actual normalized SHA-256 digest of the staged seed binary. -/
theorem canExecute_requires_pinned_digest_eq
    (manifest : PinnedManifest) (tag : String) (allowLatest : Bool)
    (target : HostTarget) (seed : SeedFile) (hashFn : BytePayload → String)
    (hExec : CanExecute manifest tag allowLatest target seed hashFn) :
    ∃ d : String,
      isCanonicalSha256Hex d = true ∧
      lookupPinned manifest tag target = some d ∧
      normalizeSha256Hex (hashFn seed.payload) = some d := by
  rcases hExec with ⟨d, k, hGate⟩
  have hEq := verifyGate_allow_implies_digest_eq_pinned manifest tag allowLatest target seed hashFn d k hGate
  rcases hEq with ⟨hPin, hAct, _⟩
  exact ⟨d, lookupPinned_isCanonical manifest tag target d hPin, hPin, hAct⟩

/-- Theorem 20 (Core R2 Fail-Closed — Missing Pinned Digest):
    If `lookupPinned manifest tag target = none` (missing tag, unsupported target, empty manifest,
    or malformed manifest entry), the gate fails closed and execution is impossible. -/
theorem verifyGate_fails_closed_on_missing_digest
    (manifest : PinnedManifest) (tag : String) (allowLatest : Bool)
    (target : HostTarget) (seed : SeedFile) (hashFn : BytePayload → String)
    (hMiss : lookupPinned manifest tag target = none) :
    ¬ CanExecute manifest tag allowLatest target seed hashFn := by
  intro hExec
  rcases canExecute_requires_pinned_digest_eq manifest tag allowLatest target seed hashFn hExec with
    ⟨d, _, hPin, _⟩
  rw [hMiss] at hPin
  cases hPin

/-- Theorem 21 (Core R2 Fail-Closed — Digest Mismatch):
    If the actual seed's normalized SHA-256 digest differs from the pinned digest,
    the gate fails closed and execution is impossible. -/
theorem verifyGate_fails_closed_on_mismatch
    (manifest : PinnedManifest) (tag : String) (allowLatest : Bool)
    (target : HostTarget) (seed : SeedFile) (hashFn : BytePayload → String)
    (expected actual : String)
    (hPin : lookupPinned manifest tag target = some expected)
    (hAct : normalizeSha256Hex (hashFn seed.payload) = some actual)
    (hNe : actual ≠ expected) :
    ¬ CanExecute manifest tag allowLatest target seed hashFn := by
  intro hExec
  rcases canExecute_requires_pinned_digest_eq manifest tag allowLatest target seed hashFn hExec with
    ⟨d, _, hPin', hAct'⟩
  rw [hPin] at hPin'
  rw [hAct] at hAct'
  cases hPin'
  cases hAct'
  exact hNe rfl

/-- Theorem 22 (Core R2 Fail-Closed — Invalid Actual Digest):
    If `hashFn seed.payload` fails 64-character hex validation, the gate fails closed. -/
theorem verifyGate_fails_closed_on_invalid_actual_digest
    (manifest : PinnedManifest) (tag : String) (allowLatest : Bool)
    (target : HostTarget) (seed : SeedFile) (hashFn : BytePayload → String)
    (hBad : normalizeSha256Hex (hashFn seed.payload) = none) :
    ¬ CanExecute manifest tag allowLatest target seed hashFn := by
  intro hExec
  rcases canExecute_requires_pinned_digest_eq manifest tag allowLatest target seed hashFn hExec with
    ⟨d, _, _, hAct⟩
  rw [hBad] at hAct
  cases hAct

/-- Theorem 23 (Core R2 Fail-Closed — Floating Latest Forbidden):
    Setting `allowLatest = true` unconditionally denies execution. -/
theorem verifyGate_fails_closed_on_allowLatest
    (manifest : PinnedManifest) (tag : String)
    (target : HostTarget) (seed : SeedFile) (hashFn : BytePayload → String) :
    ¬ CanExecute manifest tag true target seed hashFn := by
  intro hExec
  rcases hExec with ⟨d, k, hGate⟩
  have hLat := verifyGate_allow_implies_not_allowLatest manifest tag true target seed hashFn d k hGate
  cases hLat

/-- Theorem 24 (Core R2 Fail-Closed — Missing File):
    A non-existent seed file (`existsOnDisk = false`) unconditionally fails closed. -/
theorem verifyGate_fails_closed_on_missing_file
    (manifest : PinnedManifest) (tag : String) (allowLatest : Bool)
    (target : HostTarget) (seed : SeedFile) (hashFn : BytePayload → String)
    (hNoFile : seed.existsOnDisk = false) :
    ¬ CanExecute manifest tag allowLatest target seed hashFn := by
  intro hExec
  rcases hExec with ⟨d, k, hGate⟩
  have hEx := verifyGate_allow_implies_existsOnDisk manifest tag allowLatest target seed hashFn d k hGate
  rw [hNoFile] at hEx
  cases hEx

/-- Theorem 25 (Core R2 Fail-Closed — Pre-Verification Executable Mode):
    A candidate binary that already has executable permissions (`mode0755`) before verification
    is unconditionally rejected. -/
theorem verifyGate_fails_closed_on_pre_chmod_exec
    (manifest : PinnedManifest) (tag : String) (allowLatest : Bool)
    (target : HostTarget) (seed : SeedFile) (hashFn : BytePayload → String)
    (hExecMode : seed.mode = .mode0755) :
    ¬ CanExecute manifest tag allowLatest target seed hashFn := by
  intro hExec
  rcases hExec with ⟨d, k, hGate⟩
  have hMode := verifyGate_allow_implies_mode0600 manifest tag allowLatest target seed hashFn d k hGate
  rw [hExecMode] at hMode
  cases hMode

/-- Theorem 26 (Exact Complete Characterization of `CanExecute`):
    `CanExecute` holds if and only if all five R2 security invariants hold simultaneously. -/
theorem canExecute_iff
    (manifest : PinnedManifest) (tag : String) (allowLatest : Bool)
    (target : HostTarget) (seed : SeedFile) (hashFn : BytePayload → String) :
    CanExecute manifest tag allowLatest target seed hashFn ↔
      (allowLatest = false ∧
       seed.existsOnDisk = true ∧
       seed.mode = .mode0600 ∧
       ∃ d : String,
         lookupPinned manifest tag target = some d ∧
         normalizeSha256Hex (hashFn seed.payload) = some d) := by
  constructor
  · intro hExec
    rcases hExec with ⟨d, k, hGate⟩
    have hLat := verifyGate_allow_implies_not_allowLatest manifest tag allowLatest target seed hashFn d k hGate
    have hEx := verifyGate_allow_implies_existsOnDisk manifest tag allowLatest target seed hashFn d k hGate
    have hMode := verifyGate_allow_implies_mode0600 manifest tag allowLatest target seed hashFn d k hGate
    rcases verifyGate_allow_implies_digest_eq_pinned manifest tag allowLatest target seed hashFn d k hGate with
      ⟨hPin, hAct, _⟩
    exact ⟨hLat, hEx, hMode, d, hPin, hAct⟩
  · rintro ⟨hLat, hEx, hMode, d, hPin, hAct⟩
    refine ⟨d, { tag := tag, target := target, verifiedDigest := d }, ?_⟩
    simp [verifyBeforeExecGate, hLat, hEx, hMode, hPin, hAct]

/-- Theorem 27 (Cryptographic Uniqueness Under Collision Resistance):
    If `hashFn` is collision-resistant, any two seed files authorized for the same
    `(manifest, tag, target)` must contain byte-for-byte identical payloads. -/
theorem collision_resistant_unique_authorized_payload
    (manifest : PinnedManifest) (tag : String) (target : HostTarget)
    (seed1 seed2 : SeedFile) (hashFn : BytePayload → String)
    (hCR : CollisionResistant hashFn)
    (h1 : CanExecute manifest tag false target seed1 hashFn)
    (h2 : CanExecute manifest tag false target seed2 hashFn) :
    seed1.payload = seed2.payload := by
  rcases canExecute_requires_pinned_digest_eq manifest tag false target seed1 hashFn h1 with
    ⟨d1, _, hPin1, hAct1⟩
  rcases canExecute_requires_pinned_digest_eq manifest tag false target seed2 hashFn h2 with
    ⟨d2, _, hPin2, hAct2⟩
  rw [hPin1] at hPin2
  cases hPin2
  exact hCR seed1.payload seed2.payload d1 hAct1 hAct2

/-- Theorem 28 (Tampered Payload Refutation Under Collision Resistance):
    Under a collision-resistant hash, any payload mutation relative to an authorized seed
    is rejected by the R2 verification gate. -/
theorem tampered_payload_rejected_under_cr
    (manifest : PinnedManifest) (tag : String) (target : HostTarget)
    (good tampered : SeedFile) (hashFn : BytePayload → String)
    (hCR : CollisionResistant hashFn)
    (hGood : CanExecute manifest tag false target good hashFn)
    (hDiff : tampered.payload ≠ good.payload) :
    ¬ CanExecute manifest tag false target tampered hashFn := by
  intro hBad
  exact hDiff (collision_resistant_unique_authorized_payload manifest tag target tampered good hashFn hCR hBad hGood)

/-- Theorem 29 (Provenance Record Soundness):
    Every `zed.bootstrap.seed.v1` provenance record emitted by `stageAndExecute` carries
    `seedSha256Verified = true`, a canonical 64-char digest matching both the pinned manifest
    and the actual seed binary, and a matching content-addressed cache key. -/
theorem stageAndExecute_provenance_sound
    (manifest : PinnedManifest) (tag : String) (allowLatest : Bool)
    (target : HostTarget) (seed : SeedFile) (hashFn : BytePayload → String)
    (prov : ProvenanceRecord)
    (hProv : stageAndExecute manifest tag allowLatest target seed hashFn = some prov) :
    prov.schema = "zed.bootstrap.seed.v1" ∧
    prov.seedSha256Verified = true ∧
    isCanonicalSha256Hex prov.seedSha256 = true ∧
    lookupPinned manifest tag target = some prov.seedSha256 ∧
    normalizeSha256Hex (hashFn seed.payload) = some prov.seedSha256 ∧
    prov.cacheKey.verifiedDigest = prov.seedSha256 := by
  unfold stageAndExecute at hProv
  cases hGate : verifyBeforeExecGate manifest tag allowLatest target seed hashFn with
  | deny _ => simp [hGate] at hProv
  | allow d k =>
    simp only [hGate, Option.some.injEq] at hProv
    subst hProv
    rcases verifyGate_allow_implies_digest_eq_pinned manifest tag allowLatest target seed hashFn d k hGate with
      ⟨hPin, hAct, rfl⟩
    exact ⟨rfl, rfl, lookupPinned_isCanonical manifest tag target d hPin, hPin, hAct, rfl⟩

/-- Theorem 30 (Manifest Immutability Stability):
    An immutable manifest guarantees deterministic, identical gate decisions across replays. -/
theorem manifest_immutability_deterministic
    (m0 m1 : PinnedManifest) (hImm : ManifestImmutable m0 m1)
    (tag : String) (allowLatest : Bool) (target : HostTarget)
    (seed : SeedFile) (hashFn : BytePayload → String) :
    verifyBeforeExecGate m0 tag allowLatest target seed hashFn =
    verifyBeforeExecGate m1 tag allowLatest target seed hashFn := by
  rw [hImm]

/-- Theorem 31 (Verify-Before-Chmod-Before-Exec Lifecycle Soundness):
    Any execution trace starting from `staged0600 seed` that reaches `executed d prov`
    in the operational step relation MUST have satisfied `CanExecute` on `seed` with
    `lookupPinned = some d` and `normalizeSha256Hex (hashFn seed.payload) = some d`. -/
theorem lifecycle_executed_implies_verified_before_chmod
    (manifest : PinnedManifest) (tag : String) (allowLatest : Bool)
    (target : HostTarget) (seed : SeedFile) (hashFn : BytePayload → String)
    (d : String) (prov : ProvenanceRecord)
    (hTrace : BootstrapSteps manifest tag allowLatest target hashFn
      (.staged0600 seed) (.executed d prov)) :
    CanExecute manifest tag allowLatest target seed hashFn ∧
    lookupPinned manifest tag target = some d ∧
    normalizeSha256Hex (hashFn seed.payload) = some d ∧
    prov.seedSha256Verified = true := by
  cases hTrace with
  | step hStep1 hRest1 =>
    cases hStep1 with
    | verify _ d1 k1 hGate =>
      cases hRest1 with
      | step hStep2 hRest2 =>
        cases hStep2 with
        | promoteChmod =>
          cases hRest2 with
          | step hStep3 hRest3 =>
            cases hStep3 with
            | execVerified =>
              cases hRest3 with
              | refl =>
                rcases verifyGate_allow_implies_digest_eq_pinned
                    manifest tag allowLatest target seed hashFn d k1 hGate with
                  ⟨hPin, hAct, _⟩
                exact ⟨⟨d, k1, hGate⟩, hPin, hAct, rfl⟩
              | step hImpossible _ =>
                cases hImpossible

/-! ## Section 6: Concrete Negative-Control Refutation Theorems (Buggy Variants Fail) -/

/-- Sample valid 64-char SHA-256 hex digests for concrete refutations and witnesses. -/
def digestLinuxV090 : String :=
  "c6e2fe4a0c2be3b0300652653b7dd4cb5a8204857aef3591bbd20670b2797164"

def digestLinuxV090Upper : String :=
  "C6E2FE4A0C2BE3B0300652653B7DD4CB5A8204857AEF3591BBD20670B2797164"

def digestTampered : String :=
  "c6e2fe4a0c2be3b0300652653b7dd4cb5a8204857aef3591bbd20670b2797165"

def digestPrefixCollision : String :=
  "c6e2fe4a00000000000000000000000000000000000000000000000000000000"

/-- Deterministic mock hash function mapping concrete witness payloads to 64-char hex strings. -/
def witnessHash (p : BytePayload) : String :=
  match p with
  | [1, 2, 3] => digestLinuxV090
  | [1, 2, 4] => digestLinuxV090Upper
  | [9, 9, 9] => digestTampered
  | [8, 8, 8] => digestPrefixCollision
  | _ => "not-a-valid-sha256"

/-- Buggy Variant 1: Fails OPEN when pinned digest is missing (executes unpinned binary). -/
def buggyGateFailOpenOnMissing
    (manifest : PinnedManifest) (tag : String) (target : HostTarget)
    (seed : SeedFile) (hashFn : BytePayload → String) : Bool :=
  if !seed.existsOnDisk then false
  else
    match lookupPinned manifest tag target with
    | none => true
    | some expected => normalizeSha256Hex (hashFn seed.payload) == some expected

/-- Negative Control 1: Buggy fail-open-on-missing gate violates the pinned-manifest requirement. -/
theorem neg_control_fail_open_on_missing_digest :
    ¬ (∀ (m : PinnedManifest) (tag : String) (tgt : HostTarget)
         (seed : SeedFile) (h : BytePayload → String),
        buggyGateFailOpenOnMissing m tag tgt seed h = true →
        ∃ d, lookupPinned m tag tgt = some d) := by
  intro hAll
  have hRun :
      buggyGateFailOpenOnMissing [] "v0.9.0" .x86_64Linux
        { existsOnDisk := true, mode := .mode0600, payload := [9, 9, 9] } witnessHash = true := by
    rfl
  rcases hAll [] "v0.9.0" .x86_64Linux
      { existsOnDisk := true, mode := .mode0600, payload := [9, 9, 9] } witnessHash hRun with
    ⟨d, hPin⟩
  simp [lookupPinned] at hPin

/-- Buggy Variant 2: Checks manifest presence and file existence, but skips SHA-256 comparison. -/
def buggyGateSkipHashCompare
    (manifest : PinnedManifest) (tag : String) (target : HostTarget)
    (seed : SeedFile) : Bool :=
  seed.existsOnDisk && (lookupPinned manifest tag target).isSome

/-- Negative Control 2: Skipping SHA-256 equality allows a tampered payload to pass. -/
theorem neg_control_skip_hash_compare :
    ¬ (∀ (m : PinnedManifest) (tag : String) (tgt : HostTarget)
         (seed : SeedFile) (h : BytePayload → String),
        buggyGateSkipHashCompare m tag tgt seed = true →
        normalizeSha256Hex (h seed.payload) = lookupPinned m tag tgt) := by
  intro hAll
  have hRun :
      buggyGateSkipHashCompare zedV090PinnedManifest "v0.9.0" .x86_64Linux
        { existsOnDisk := true, mode := .mode0600, payload := [9, 9, 9] } = true := by
    decide
  have hEq :=
    hAll zedV090PinnedManifest "v0.9.0" .x86_64Linux
      { existsOnDisk := true, mode := .mode0600, payload := [9, 9, 9] } witnessHash hRun
  have hNe :
      normalizeSha256Hex (witnessHash [9, 9, 9]) ≠
      lookupPinned zedV090PinnedManifest "v0.9.0" .x86_64Linux := by
    decide
  exact hNe hEq

/-- Buggy Variant 3: Compares only the first 8 hex characters (prefix-only check). -/
def buggyGatePrefix8Only
    (manifest : PinnedManifest) (tag : String) (target : HostTarget)
    (seed : SeedFile) (hashFn : BytePayload → String) : Bool :=
  match lookupPinned manifest tag target, normalizeSha256Hex (hashFn seed.payload) with
  | some expected, some actual => expected.toList.take 8 == actual.toList.take 8
  | _, _ => false

/-- Negative Control 3: Prefix-only digest comparison accepts a distinct full 256-bit digest. -/
theorem neg_control_prefix8_only_accepts_collision :
    ¬ (∀ (m : PinnedManifest) (tag : String) (tgt : HostTarget)
         (seed : SeedFile) (h : BytePayload → String),
        buggyGatePrefix8Only m tag tgt seed h = true →
        normalizeSha256Hex (h seed.payload) = lookupPinned m tag tgt) := by
  intro hAll
  have hRun :
      buggyGatePrefix8Only zedV090PinnedManifest "v0.9.0" .x86_64Linux
        { existsOnDisk := true, mode := .mode0600, payload := [8, 8, 8] } witnessHash = true := by
    decide
  have hEq :=
    hAll zedV090PinnedManifest "v0.9.0" .x86_64Linux
      { existsOnDisk := true, mode := .mode0600, payload := [8, 8, 8] } witnessHash hRun
  have hNe :
      normalizeSha256Hex (witnessHash [8, 8, 8]) ≠
      lookupPinned zedV090PinnedManifest "v0.9.0" .x86_64Linux := by
    decide
  exact hNe hEq

/-- Buggy Variant 4: Permits pre-verification `chmod 0755` executable staging. -/
def buggyGateAllowsPreChmod
    (manifest : PinnedManifest) (tag : String) (target : HostTarget)
    (seed : SeedFile) (hashFn : BytePayload → String) : Bool :=
  if !seed.existsOnDisk then false
  else
    match lookupPinned manifest tag target, normalizeSha256Hex (hashFn seed.payload) with
    | some expected, some actual => actual == expected
    | _, _ => false

/-- Negative Control 4: Omitting the `mode0600` pre-verification check permits pre-executable files. -/
theorem neg_control_pre_chmod_violates_nonexec_staging :
    ¬ (∀ (m : PinnedManifest) (tag : String) (tgt : HostTarget)
         (seed : SeedFile) (h : BytePayload → String),
        buggyGateAllowsPreChmod m tag tgt seed h = true →
        seed.mode = .mode0600) := by
  intro hAll
  have hRun :
      buggyGateAllowsPreChmod zedV090PinnedManifest "v0.9.0" .x86_64Linux
        { existsOnDisk := true, mode := .mode0755, payload := [1, 2, 3] } witnessHash = true := by
    decide
  have hMode :=
    hAll zedV090PinnedManifest "v0.9.0" .x86_64Linux
      { existsOnDisk := true, mode := .mode0755, payload := [1, 2, 3] } witnessHash hRun
  cases hMode

/-- Buggy Variant 5: Allows floating `--allow-latest` without rejecting mutable tags. -/
def buggyGateAllowsFloatingLatest
    (manifest : PinnedManifest) (tag : String) (_allowLatest : Bool) (target : HostTarget)
    (seed : SeedFile) (hashFn : BytePayload → String) : Bool :=
  if !seed.existsOnDisk || seed.mode != .mode0600 then false
  else
    match lookupPinned manifest tag target, normalizeSha256Hex (hashFn seed.payload) with
    | some expected, some actual => actual == expected
    | _, _ => false

/-- Negative Control 5: Ignoring `allowLatest` violates immutable-pinning enforcement. -/
theorem neg_control_allows_floating_latest :
    ¬ (∀ (m : PinnedManifest) (tag : String) (allowLatest : Bool) (tgt : HostTarget)
         (seed : SeedFile) (h : BytePayload → String),
        buggyGateAllowsFloatingLatest m tag allowLatest tgt seed h = true →
        allowLatest = false) := by
  intro hAll
  have hRun :
      buggyGateAllowsFloatingLatest zedV090PinnedManifest "v0.9.0" true .x86_64Linux
        { existsOnDisk := true, mode := .mode0600, payload := [1, 2, 3] } witnessHash = true := by
    decide
  have hLat :=
    hAll zedV090PinnedManifest "v0.9.0" true .x86_64Linux
      { existsOnDisk := true, mode := .mode0600, payload := [1, 2, 3] } witnessHash hRun
  cases hLat

/-! ## Section 7: Executable `rfl` / `decide` Verification Witnesses -/

/-- Witness 1 (`rfl`): Valid staged `v0.9.0` x86_64-linux binary passes the R2 gate. -/
theorem witness_v090_x86_64_linux_allowed :
    verifyBeforeExecGate zedV090PinnedManifest "v0.9.0" false .x86_64Linux
      { existsOnDisk := true, mode := .mode0600, payload := [1, 2, 3] } witnessHash =
    .allow digestLinuxV090
      { tag := "v0.9.0", target := .x86_64Linux, verifiedDigest := digestLinuxV090 } := by
  rfl

/-- Witness 2 (`rfl`): Uppercase SHA-256 hex digest normalizes to lowercase and passes the R2 gate. -/
theorem witness_v090_uppercase_hex_normalized_allowed :
    verifyBeforeExecGate zedV090PinnedManifest "v0.9.0" false .x86_64Linux
      { existsOnDisk := true, mode := .mode0600, payload := [1, 2, 4] } witnessHash =
    .allow digestLinuxV090
      { tag := "v0.9.0", target := .x86_64Linux, verifiedDigest := digestLinuxV090 } := by
  rfl

/-- Witness 3 (`rfl`): Tampered binary (1-nibble digest mismatch) fails closed. -/
theorem witness_v090_digest_mismatch_denied :
    verifyBeforeExecGate zedV090PinnedManifest "v0.9.0" false .x86_64Linux
      { existsOnDisk := true, mode := .mode0600, payload := [9, 9, 9] } witnessHash =
    .deny (.digestMismatch digestLinuxV090 digestTampered) := by
  rfl

/-- Witness 4 (`rfl`): Missing pinned tag (`v0.8.9`) fails closed with `missingPinnedDigest`. -/
theorem witness_missing_pinned_tag_denied :
    verifyBeforeExecGate zedV090PinnedManifest "v0.8.9" false .x86_64Linux
      { existsOnDisk := true, mode := .mode0600, payload := [1, 2, 3] } witnessHash =
    .deny .missingPinnedDigest := by
  rfl

/-- Witness 5 (`rfl`): Floating `--allow-latest` fails closed with `mutableLatestForbidden`. -/
theorem witness_floating_latest_denied :
    verifyBeforeExecGate zedV090PinnedManifest "v0.9.0" true .x86_64Linux
      { existsOnDisk := true, mode := .mode0600, payload := [1, 2, 3] } witnessHash =
    .deny .mutableLatestForbidden := by
  rfl

/-- Witness 6 (`rfl`): Pre-chmod `mode0755` binary fails closed with `alreadyExecutableBeforeVerify`. -/
theorem witness_pre_chmod_exec_denied :
    verifyBeforeExecGate zedV090PinnedManifest "v0.9.0" false .x86_64Linux
      { existsOnDisk := true, mode := .mode0755, payload := [1, 2, 3] } witnessHash =
    .deny .alreadyExecutableBeforeVerify := by
  rfl

/-- Witness 7 (`rfl`): Non-existent binary fails closed with `missingFile`. -/
theorem witness_missing_file_denied :
    verifyBeforeExecGate zedV090PinnedManifest "v0.9.0" false .x86_64Linux
      { existsOnDisk := false, mode := .mode0600, payload := [1, 2, 3] } witnessHash =
    .deny .missingFile := by
  rfl

/-- Witness 8 (`decide`): All 6 pinned entries in `zedV090PinnedManifest` are valid canonical 64-char hex digests. -/
theorem witness_v090_manifest_all_six_canonical :
    zedV090PinnedManifest.length = 6 ∧
    zedV090PinnedManifest.all (fun e => isCanonicalSha256Hex e.digestHex) = true := by
  decide

end ZedVerify.ImmutableBootstrapSeedSha256GateSound
