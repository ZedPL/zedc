/-
  Zero-Trust Lean 4.36.0 Formal Soundness Proofs:
  Codex C1 & C2 Single Immutable Source Snapshot Verified-Build Digest Binding,
  TOCTOU Immunity, Fail-Closed `--verified-only` Rejection, and Real Coverage Monotonicity
  (`zed/selfhost/zedc_full/native_build.zed`,
   `zed/selfhost/zedc_full/native_build_verify_obj.zed`,
   `zed/selfhost/zedc_full/pipeline_wire.zed`,
   `zed/selfhost/zedc_full/verified_dispatch_guard.zed`,
   `zed/selfhost/zedc_full/cover_inv.zed`,
   `zed/selfhost/zedc_full/cover_runner.zed`)
  Repository: ZedPL/zedc (pure-Zed self-hosted compiler)
  Module: verify/lean/CodexC1C2SingleSnapshotBuildSound.lean

  Standalone zero-import (`Init` only), zero-trust (`--trust=0 -DwarningAsError=true`),
  kernel-checked formal proofs establishing:

    1. **C1 Canonical Immutable Source Snapshot Framing & Injectivity**:
       - Models `compute_source_snapshot_digest` from `native_build_verify_obj.zed` with
         domain tag, entry module, entry count, per-module `missing` vs `present:len:bytes`
         tagging, and length-prefixed framing.
       - Proves missing modules and present empty files (`none` vs `some []`) never collide,
         full snapshot framing `encodeSnapshot` is strictly injective, and under any
         collision-resistant digest `H`, distinct snapshots yield distinct
         `source_snapshot_blake3` digests (sensitive to entry module, module order, and
         any single-byte content mutation).
    2. **C1 Verified Object Binding, ELF64 Hygiene Audit & TOCTOU Immunity**:
       - Models `extract_verified_x64_unit_from_obj`, `check_size_budget`,
         `audit_native_x64_artifact`, `bind_verified_x64_obj`, and `link_verified_obj_artifact`.
       - Proves fail-closed rejection on invalid headers, non-`ET_REL` objects, empty `.text`,
         over-budget binaries, and DWARF sections under `--no-dwarf`/`--strip`.
       - Proves exact binding of `(sourceSnapshotDigest, verifiedObjDigest, outDigest)` and
         full TOCTOU immunity: arbitrary filesystem mutations between snapshot capture/verify
         and link cannot alter the emitted artifact bytes, extracted `.text`/`.rodata` unit,
         or cryptographic digests.
    3. **C1 Fail-Closed `--verified-only` Dispatch Guard & Pipeline Wire**:
       - Models `guard_and_dispatch_output` (`verified_dispatch_guard.zed`) and
         `handle_verified_fallback` / `compile_loaded_workspace` (`pipeline_wire.zed`).
       - Proves fail-closed rejection BEFORE any compile or output write whenever
         `--verified-only`, `--pipeline-report`, or `--proof-report` targets an unsupported
         verification backend (`wroteOutput = false`, `artifactBytes = []`, `exitCode = 1`).
       - Proves `--verified-only` rejects every fallback path (`errVerifiedOnlyRejected`) with
         recorded `FallbackLedger`, never invokes `fallback_fn`, and guarantees every `.ok`
         outcome under `--verified-only` has `status = .verified` and empty fallback ledger.
    4. **C2 Real Static/Dynamic Coverage Conservation, Monotonicity & Fail-Closed Threshold**:
       - Models `CoverInventory`, `CoverTrace`, `finalize_cover_report`, multi-test trace
         accumulation, and `--min-coverage <0..100>` gating (`cover_inv.zed`, `cover_runner.zed`).
       - Proves exact partition conservation (`executed + unvisited = total_funcs`,
         `taken + untaken = total_branches`), 100% upper bounds on all percentages,
         pointwise trace monotonicity across all counts and floor percentages, antitone
         unvisited/untaken counts, monotonicity under adding passing tests, and fail-closed
         `--min-coverage` rejection (including out-of-range thresholds `> 100`).
    5. **Master Composition & Negative-Control Counterexample Theorems**:
       - Composes C1 + C2 into `codex_c1_c2_single_snapshot_build_sound`.
       - Proves 6 negative-control counterexamples demonstrating the exact bug classes
         eliminated: two-read TOCTOU tampering, unframed concatenation & missing-vs-empty
         collision, unguarded `--verified-only` fallback leak, unguarded target dispatch write,
         stub 100% coverage masking unvisited functions, and non-monotone coverage aggregation.
-/

namespace ZedVerify.CodexC1C2SingleSnapshotBuildSound

/-! ============================================================================
    Part 1: C1 Canonical Immutable Source Snapshot Framing & Injectivity
    ============================================================================ -/

/-- Canonical module identifier (abstracting module path strings). -/
abbrev ModId := Nat

/-- Byte sequence (abstracting UTF-8 source bytes and ELF64 artifact bytes). -/
abbrev ByteSeq := List Nat

/-- Mutable external filesystem mapping module IDs to optional file contents. -/
abbrev Filesystem := ModId → Option ByteSeq

/-- One immutable module entry captured into a workspace source snapshot. -/
structure SnapshotEntry where
  modId   : ModId
  content : Option ByteSeq
  deriving DecidableEq, Repr

/-- Immutable workspace source snapshot captured once before verify/compile/link. -/
structure SourceSnapshot where
  entryMod : ModId
  entries  : List SnapshotEntry
  deriving DecidableEq, Repr

/-- Captures an immutable `SourceSnapshot` from filesystem `fs` at a single instant. -/
def captureSnapshot (fs : Filesystem) (entry : ModId) (order : List ModId) : SourceSnapshot :=
  { entryMod := entry
    entries  := order.map (fun m => { modId := m, content := fs m }) }

/-- Domain-separation tag mirroring `"zed.native_build.snapshot.v1"`. -/
def SNAPSHOT_DOMAIN_TAG : Nat := 0x5A454401

/-- Distinct presence tags separating missing modules (`0`) from present modules (`1`). -/
def TAG_MISSING : Nat := 0
def TAG_PRESENT : Nat := 1

/-- Prefix-free canonical encoding of one `SnapshotEntry`:
    - `none`     ↦ `[modId, TAG_MISSING]`
    - `some bs`  ↦ `[modId, TAG_PRESENT, bs.length] ++ bs` -/
def encodeEntry (e : SnapshotEntry) : ByteSeq :=
  match e.content with
  | none    => [e.modId, TAG_MISSING]
  | some bs => [e.modId, TAG_PRESENT, bs.length] ++ bs

/-- Concatenated encoding of a list of snapshot entries. -/
def encodeEntries : List SnapshotEntry → ByteSeq
  | []      => []
  | e :: es => encodeEntry e ++ encodeEntries es

/-- Canonical encoding of a full `SourceSnapshot` with domain tag, `entryMod`, and entry count. -/
def encodeSnapshot (s : SourceSnapshot) : ByteSeq :=
  [SNAPSHOT_DOMAIN_TAG, s.entryMod, s.entries.length] ++ encodeEntries s.entries

/-- Snapshot digest computed via hash function `H` over canonical framing. -/
def snapshotDigest {Digest : Type} (H : ByteSeq → Digest) (s : SourceSnapshot) : Digest :=
  H (encodeSnapshot s)

/-- Helper: list append cancellation when prefixes have equal length. -/
theorem list_append_eq_of_length_eq {α : Type} {a b c d : List α}
    (hlen : a.length = b.length) (heq : a ++ c = b ++ d) : a = b ∧ c = d := by
  induction a generalizing b with
  | nil =>
    cases b with
    | nil => exact ⟨rfl, heq⟩
    | cons _ _ => simp at hlen
  | cons x xs ih =>
    cases b with
    | nil => simp at hlen
    | cons y ys =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      simp only [List.cons_append, List.cons.injEq] at heq
      rcases heq with ⟨rfl, hrest⟩
      rcases ih hlen hrest with ⟨rfl, rfl⟩
      exact ⟨rfl, rfl⟩

/-- Theorem 1: Missing module (`none`) NEVER collides with a present empty file (`some []`). -/
theorem encodeEntry_missing_ne_present_empty (m : ModId) :
    encodeEntry { modId := m, content := none } ≠
    encodeEntry { modId := m, content := some [] } := by
  simp [encodeEntry, TAG_MISSING, TAG_PRESENT]

/-- Theorem 2: `encodeEntry` is prefix-free (self-delimiting) for any trailing bytes. -/
theorem encodeEntry_prefix_free (e1 e2 : SnapshotEntry) (r1 r2 : ByteSeq)
    (h : encodeEntry e1 ++ r1 = encodeEntry e2 ++ r2) :
    e1 = e2 ∧ r1 = r2 := by
  cases e1 with
  | mk m1 c1 =>
    cases e2 with
    | mk m2 c2 =>
      cases c1 with
      | none =>
        cases c2 with
        | none =>
          simp only [encodeEntry, List.cons_append, List.nil_append, List.cons.injEq] at h
          rcases h with ⟨rfl, _, rfl⟩
          exact ⟨rfl, rfl⟩
        | some b2 =>
          simp [encodeEntry, TAG_MISSING, TAG_PRESENT] at h
      | some b1 =>
        cases c2 with
        | none =>
          simp [encodeEntry, TAG_MISSING, TAG_PRESENT] at h
        | some b2 =>
          simp only [encodeEntry, List.cons_append, List.nil_append, List.cons.injEq] at h
          rcases h with ⟨rfl, _, hlen, htail⟩
          rcases list_append_eq_of_length_eq hlen htail with ⟨rfl, rfl⟩
          exact ⟨rfl, rfl⟩

/-- Theorem 3: `encodeEntry` is strictly injective. -/
theorem encodeEntry_injective {e1 e2 : SnapshotEntry}
    (h : encodeEntry e1 = encodeEntry e2) : e1 = e2 := by
  have h' : encodeEntry e1 ++ [] = encodeEntry e2 ++ [] := by simpa using h
  exact (encodeEntry_prefix_free e1 e2 [] [] h').1

/-- Theorem 4: `encodeEntries` is injective on equal-length entry lists. -/
theorem encodeEntries_injective_of_length_eq {xs ys : List SnapshotEntry}
    (hlen : xs.length = ys.length) (h : encodeEntries xs = encodeEntries ys) :
    xs = ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons _ _ => simp at hlen
  | cons x xs ih =>
    cases ys with
    | nil => simp at hlen
    | cons y ys =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      simp only [encodeEntries] at h
      rcases encodeEntry_prefix_free x y (encodeEntries xs) (encodeEntries ys) h with ⟨rfl, hrest⟩
      rw [ih hlen hrest]

/-- Theorem 5: Full canonical snapshot framing `encodeSnapshot` is strictly injective. -/
theorem encodeSnapshot_injective {s1 s2 : SourceSnapshot}
    (h : encodeSnapshot s1 = encodeSnapshot s2) : s1 = s2 := by
  cases s1 with
  | mk em1 es1 =>
    cases s2 with
    | mk em2 es2 =>
      simp only [encodeSnapshot, List.cons_append, List.nil_append, List.cons.injEq] at h
      rcases h with ⟨_, rfl, hlen, hent⟩
      have hes : es1 = es2 := encodeEntries_injective_of_length_eq hlen hent
      rw [hes]

/-- Theorem 6: Under any collision-resistant hash `H`, `snapshotDigest H` is injective. -/
theorem snapshotDigest_injective_of_cr {Digest : Type} (H : ByteSeq → Digest)
    (hCR : ∀ a b, H a = H b → a = b) {s1 s2 : SourceSnapshot}
    (hEq : snapshotDigest H s1 = snapshotDigest H s2) : s1 = s2 :=
  encodeSnapshot_injective (hCR _ _ hEq)

/-- Theorem 7: Changing `entryMod` strictly changes the canonical snapshot encoding. -/
theorem encodeSnapshot_entryMod_sensitive {s1 s2 : SourceSnapshot}
    (hne : s1.entryMod ≠ s2.entryMod) :
    encodeSnapshot s1 ≠ encodeSnapshot s2 := by
  intro h
  have hs := encodeSnapshot_injective h
  exact hne (congrArg SourceSnapshot.entryMod hs)

/-- Theorem 8: Mutating any single module entry strictly changes the canonical snapshot encoding. -/
theorem encodeSnapshot_entry_sensitive (em : ModId) (pre suf : List SnapshotEntry)
    (e1 e2 : SnapshotEntry) (hne : e1 ≠ e2) :
    encodeSnapshot { entryMod := em, entries := pre ++ e1 :: suf } ≠
    encodeSnapshot { entryMod := em, entries := pre ++ e2 :: suf } := by
  intro h
  have hs := encodeSnapshot_injective h
  have hes : pre ++ e1 :: suf = pre ++ e2 :: suf := congrArg SourceSnapshot.entries hs
  have htail := List.append_cancel_left hes
  exact hne (List.cons.inj htail).1

/-! ============================================================================
    Part 2: C1 Verified Object Binding, ELF64 Hygiene Audit & TOCTOU Immunity
    ============================================================================ -/

/-- Output artifact kind (`emit-obj` vs `build`). -/
inductive ArtifactKind where
  | relocObj
  | linkedExec
  deriving DecidableEq, Repr

/-- Extracted verified x86-64 machine-code unit (`.text`, `.rodata`, instruction count). -/
structure NativeX64Unit where
  code      : ByteSeq
  rodata    : ByteSeq
  instCount : Nat
  deriving DecidableEq, Repr

/-- Verified relocatable ELF64 object produced by the verified compiler pipeline. -/
structure VerifiedObj where
  rawBytes    : ByteSeq
  headerValid : Bool
  isEtRel     : Bool
  hasDwarf    : Bool
  unit        : Option NativeX64Unit
  deriving DecidableEq, Repr

/-- Build CLI options governing strip, DWARF hygiene, size budget, and artifact kind. -/
structure BuildCliOpts where
  strip           : Bool
  noDwarf         : Bool
  sizeBudget      : Nat
  sourceDateEpoch : Nat
  kind            : ArtifactKind
  deriving DecidableEq, Repr

/-- Structured native build output binding output, verified object, and snapshot digests. -/
structure NativeBuildOutput (Digest : Type) where
  outBytes             : ByteSeq
  linkedUnit           : NativeX64Unit
  outDigest            : Digest
  verifiedObjDigest    : Digest
  sourceSnapshotDigest : Digest
  certsVerified        : Nat
  constSpecialized     : Bool
  deriving DecidableEq, Repr

/-- Extracts verified `.text`/`.rodata` from `obj`, failing closed on invalid header,
    non-`ET_REL`, missing `.text`, or empty `.text` (`extract_verified_x64_unit_from_obj`). -/
def extractVerifiedUnit (obj : VerifiedObj) : Except String NativeX64Unit :=
  if !obj.headerValid then
    .error "verified object header invalid"
  else if !obj.isEtRel then
    .error "verified object header invalid: expected little-endian ET_REL ELF64"
  else
    match obj.unit with
    | none => .error "verified object missing non-empty .text section"
    | some u =>
      if u.code.isEmpty then
        .error "verified object missing non-empty .text section"
      else
        .ok u

/-- Checks emitted byte length against `--size-budget` (`0` disables cap). -/
def checkSizeBudget (bytesLen sizeBudget : Nat) : Except String Unit :=
  if sizeBudget > 0 && bytesLen > sizeBudget then
    .error "emitted binary exceeds --size-budget"
  else
    .ok ()

/-- Audits emitted x86-64 ELF64 artifact fail-closed for size budget, DWARF hygiene under
    `--no-dwarf`/`--strip`, and executable/object header validity (`audit_native_x64_artifact`). -/
def auditNativeArtifact (outBytes : ByteSeq) (hasDwarf isExec strip noDwarf : Bool)
    (sizeBudget : Nat) (execAuditOk objHdrOk : Bool) : Except String Unit := do
  checkSizeBudget outBytes.length sizeBudget
  if (noDwarf || strip) && hasDwarf then
    .error "ELF64 hygiene failure: unexpected DWARF section under --no-dwarf/--strip"
  else if isExec then
    if execAuditOk then .ok () else .error "ELF64 executable hygiene audit failed"
  else
    if objHdrOk then .ok () else .error "ELF64 object header audit failed"

/-- Links verified object `obj` from immutable snapshot `snap` into an audited `.o` or `ET_EXEC`,
    binding `sourceSnapshotDigest`, `verifiedObjDigest`, and `outDigest`
    (`link_verified_obj_artifact`). Never reads the external filesystem. -/
def linkVerifiedObjArtifact {Digest : Type}
    (H : ByteSeq → Digest)
    (linkExec : NativeX64Unit → ByteSeq)
    (snap : SourceSnapshot)
    (obj : VerifiedObj)
    (opts : BuildCliOpts)
    (certsOk : Nat)
    (constSpec : Bool)
    (execAuditOk objHdrOk : Bool) : Except String (NativeBuildOutput Digest) :=
  let snapDigest := snapshotDigest H snap
  let objDigest  := H obj.rawBytes
  let isExec     := opts.kind == .linkedExec
  match extractVerifiedUnit obj with
  | .error m => .error m
  | .ok u =>
    let outBytes := if isExec then linkExec u else obj.rawBytes
    match auditNativeArtifact outBytes obj.hasDwarf isExec opts.strip opts.noDwarf
            opts.sizeBudget execAuditOk objHdrOk with
    | .error m => .error m
    | .ok () =>
      .ok {
        outBytes             := outBytes
        linkedUnit           := u
        outDigest            := H outBytes
        verifiedObjDigest    := objDigest
        sourceSnapshotDigest := snapDigest
        certsVerified        := certsOk
        constSpecialized     := constSpec
      }

/-- Single-snapshot verified build: captures `snap` ONCE from `fs0`, compiles `snap` with
    pure compiler `compileSnap`, and links the verified object. Any post-capture filesystem
    state `fsAfterVerify` is completely unreachable. -/
def singleSnapshotBuild {Digest : Type}
    (H : ByteSeq → Digest)
    (compileSnap : SourceSnapshot → Except String (VerifiedObj × Nat))
    (linkExec : NativeX64Unit → ByteSeq)
    (fs0 : Filesystem)
    (_fsAfterVerify : Filesystem)
    (entry : ModId)
    (order : List ModId)
    (opts : BuildCliOpts)
    (constSpec execAuditOk objHdrOk : Bool) : Except String (NativeBuildOutput Digest) :=
  let snap := captureSnapshot fs0 entry order
  match compileSnap snap with
  | .error m => .error m
  | .ok (obj, certsOk) =>
    linkVerifiedObjArtifact H linkExec snap obj opts certsOk constSpec execAuditOk objHdrOk

/-- Theorem 9: `extractVerifiedUnit` guarantees valid header, `ET_REL`, and non-empty `.text`. -/
theorem extractVerifiedUnit_sound {obj : VerifiedObj} {u : NativeX64Unit}
    (h : extractVerifiedUnit obj = .ok u) :
    obj.headerValid = true ∧ obj.isEtRel = true ∧ u.code ≠ [] := by
  unfold extractVerifiedUnit at h
  cases hv : obj.headerValid
  · simp [hv] at h
  · cases hr : obj.isEtRel
    · simp [hv, hr] at h
    · cases hu : obj.unit with
      | none => simp [hv, hr, hu] at h
      | some u0 =>
        cases he : u0.code.isEmpty
        · simp only [hv, hr, hu, he, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
            Except.ok.injEq] at h
          subst h
          refine ⟨rfl, rfl, ?_⟩
          intro hnil
          simp [hnil] at he
        · simp [hv, hr, hu, he] at h

/-- Theorem 10: `auditNativeArtifact` fails closed whenever `--size-budget` is exceeded. -/
theorem auditNativeArtifact_rejects_over_budget (outBytes : ByteSeq)
    (hasDwarf isExec strip noDwarf : Bool) (sizeBudget : Nat) (execAuditOk objHdrOk : Bool)
    (hPos : sizeBudget > 0) (hOver : outBytes.length > sizeBudget) :
    auditNativeArtifact outBytes hasDwarf isExec strip noDwarf sizeBudget execAuditOk objHdrOk =
      .error "emitted binary exceeds --size-budget" := by
  unfold auditNativeArtifact checkSizeBudget
  have hCond : (decide (sizeBudget > 0) && decide (outBytes.length > sizeBudget)) = true := by
    simp [hPos, hOver]
  simp [hCond, Bind.bind, Except.bind]

/-- Theorem 11: `auditNativeArtifact` fails closed when DWARF is present under `--no-dwarf`/`--strip`. -/
theorem auditNativeArtifact_rejects_dwarf_when_stripped (outBytes : ByteSeq)
    (isExec strip noDwarf : Bool) (sizeBudget : Nat) (execAuditOk objHdrOk : Bool)
    (hBudgetOk : sizeBudget = 0 ∨ outBytes.length ≤ sizeBudget)
    (hStrip : noDwarf = true ∨ strip = true) :
    auditNativeArtifact outBytes true isExec strip noDwarf sizeBudget execAuditOk objHdrOk =
      .error "ELF64 hygiene failure: unexpected DWARF section under --no-dwarf/--strip" := by
  unfold auditNativeArtifact checkSizeBudget
  have hBudFalse : (decide (sizeBudget > 0) && decide (outBytes.length > sizeBudget)) = false := by
    rcases hBudgetOk with rfl | hle
    · simp
    · simp [Nat.not_lt.mpr hle]
  have hOrTrue : (noDwarf || strip) = true := by
    rcases hStrip with h1 | h2
    · simp [h1]
    · simp [h2]
  simp [hBudFalse, hOrTrue, Bind.bind, Except.bind]

/-- Theorem 12: `linkVerifiedObjArtifact` binds all three cryptographic digests and the exact
    extracted verified unit whenever it succeeds. -/
theorem linkVerifiedObjArtifact_binds_digests {Digest : Type}
    (H : ByteSeq → Digest) (linkExec : NativeX64Unit → ByteSeq)
    (snap : SourceSnapshot) (obj : VerifiedObj) (opts : BuildCliOpts)
    (certsOk : Nat) (constSpec execAuditOk objHdrOk : Bool)
    (out : NativeBuildOutput Digest)
    (hOk : linkVerifiedObjArtifact H linkExec snap obj opts certsOk constSpec execAuditOk objHdrOk =
             .ok out) :
    out.sourceSnapshotDigest = snapshotDigest H snap ∧
    out.verifiedObjDigest = H obj.rawBytes ∧
    out.outDigest = H out.outBytes ∧
    extractVerifiedUnit obj = .ok out.linkedUnit := by
  unfold linkVerifiedObjArtifact at hOk
  cases hx : extractVerifiedUnit obj with
  | error m => simp [hx] at hOk
  | ok u =>
    simp only [hx] at hOk
    split at hOk
    · contradiction
    · injection hOk with hEq
      subst hEq
      exact ⟨rfl, rfl, rfl, rfl⟩

/-- Theorem 13: For `emit-obj` (`ArtifactKind.relocObj`), linked output bytes equal the
    verified object bytes and `outDigest = verifiedObjDigest`. -/
theorem linkVerifiedObjArtifact_reloc_preserves_obj {Digest : Type}
    (H : ByteSeq → Digest) (linkExec : NativeX64Unit → ByteSeq)
    (snap : SourceSnapshot) (obj : VerifiedObj) (opts : BuildCliOpts)
    (certsOk : Nat) (constSpec execAuditOk objHdrOk : Bool)
    (hReloc : opts.kind = .relocObj)
    (out : NativeBuildOutput Digest)
    (hOk : linkVerifiedObjArtifact H linkExec snap obj opts certsOk constSpec execAuditOk objHdrOk =
             .ok out) :
    out.outBytes = obj.rawBytes ∧ out.outDigest = out.verifiedObjDigest := by
  unfold linkVerifiedObjArtifact at hOk
  cases hx : extractVerifiedUnit obj with
  | error m => simp [hx] at hOk
  | ok u =>
    simp only [hx, hReloc] at hOk
    split at hOk
    · contradiction
    · injection hOk with hEq
      subst hEq
      exact ⟨rfl, rfl⟩

/-- Theorem 14 (C1 TOCTOU Immunity): Arbitrary filesystem mutation `fs1` vs `fs2` occurring
    between verify and link cannot alter ANY field of the single-snapshot verified build output. -/
theorem singleSnapshotBuild_toctou_immune {Digest : Type}
    (H : ByteSeq → Digest)
    (compileSnap : SourceSnapshot → Except String (VerifiedObj × Nat))
    (linkExec : NativeX64Unit → ByteSeq)
    (fs0 fs1 fs2 : Filesystem)
    (entry : ModId) (order : List ModId) (opts : BuildCliOpts)
    (constSpec execAuditOk objHdrOk : Bool) :
    singleSnapshotBuild H compileSnap linkExec fs0 fs1 entry order opts constSpec execAuditOk objHdrOk =
    singleSnapshotBuild H compileSnap linkExec fs0 fs2 entry order opts constSpec execAuditOk objHdrOk :=
  rfl

/-- Theorem 15: Under `singleSnapshotBuild`, the emitted `sourceSnapshotDigest` is strictly
    bound to `fs0` (the initial verified snapshot), never to post-verify `fs1`. -/
theorem singleSnapshotBuild_digest_bound_to_initial_fs {Digest : Type}
    (H : ByteSeq → Digest)
    (compileSnap : SourceSnapshot → Except String (VerifiedObj × Nat))
    (linkExec : NativeX64Unit → ByteSeq)
    (fs0 fs1 : Filesystem)
    (entry : ModId) (order : List ModId) (opts : BuildCliOpts)
    (constSpec execAuditOk objHdrOk : Bool)
    (out : NativeBuildOutput Digest)
    (hOk : singleSnapshotBuild H compileSnap linkExec fs0 fs1 entry order opts constSpec execAuditOk objHdrOk =
             .ok out) :
    out.sourceSnapshotDigest = snapshotDigest H (captureSnapshot fs0 entry order) ∧
    out.outDigest = H out.outBytes := by
  unfold singleSnapshotBuild at hOk
  cases hc : compileSnap (captureSnapshot fs0 entry order) with
  | error m => simp [hc] at hOk
  | ok pair =>
    rcases pair with ⟨obj, certsOk⟩
    simp only [hc] at hOk
    have hBind := linkVerifiedObjArtifact_binds_digests H linkExec
      (captureSnapshot fs0 entry order) obj opts certsOk constSpec execAuditOk objHdrOk out hOk
    exact ⟨hBind.1, hBind.2.2.1⟩

/-- Theorem 16: Under a collision-resistant hash `H`, two single-snapshot builds with identical
    `sourceSnapshotDigest` necessarily verified the exact same immutable source snapshot. -/
theorem singleSnapshotBuild_same_digest_same_snapshot {Digest : Type}
    (H : ByteSeq → Digest) (hCR : ∀ a b, H a = H b → a = b)
    (compileSnap : SourceSnapshot → Except String (VerifiedObj × Nat))
    (linkExec : NativeX64Unit → ByteSeq)
    (fsA fsB fsPostA fsPostB : Filesystem)
    (entryA entryB : ModId) (orderA orderB : List ModId) (opts : BuildCliOpts)
    (constSpec execAuditOk objHdrOk : Bool)
    (outA outB : NativeBuildOutput Digest)
    (hA : singleSnapshotBuild H compileSnap linkExec fsA fsPostA entryA orderA opts constSpec execAuditOk objHdrOk = .ok outA)
    (hB : singleSnapshotBuild H compileSnap linkExec fsB fsPostB entryB orderB opts constSpec execAuditOk objHdrOk = .ok outB)
    (hDigEq : outA.sourceSnapshotDigest = outB.sourceSnapshotDigest) :
    captureSnapshot fsA entryA orderA = captureSnapshot fsB entryB orderB := by
  have hbA := (singleSnapshotBuild_digest_bound_to_initial_fs H compileSnap linkExec
    fsA fsPostA entryA orderA opts constSpec execAuditOk objHdrOk outA hA).1
  have hbB := (singleSnapshotBuild_digest_bound_to_initial_fs H compileSnap linkExec
    fsB fsPostB entryB orderB opts constSpec execAuditOk objHdrOk outB hB).1
  rw [hbA, hbB] at hDigEq
  exact snapshotDigest_injective_of_cr H hCR hDigEq

/-! ============================================================================
    Part 3: C1 Fail-Closed `--verified-only` Dispatch Guard & Pipeline Wire
    ============================================================================ -/

/-- Verification pipeline availability for a normalized target triple. -/
inductive TargetCap where
  | verifiedAvailable
  | verifiedUnavailable
  deriving DecidableEq, Repr

/-- Canonical execution route selected after target normalization and gating. -/
inductive VerifiedRoute where
  | routeVerifiedPipeline
  | routeStandardCompile
  deriving DecidableEq, Repr

/-- Extracted verification/proof flags (`verified_dispatch_guard.zed`). -/
structure VerifiedFlagSet where
  verifiedOnly   : Bool
  pipelineReport : Bool
  proofReport    : Bool
  deriving DecidableEq, Repr

/-- Returns `true` iff any verification/proof flag requiring the verified pipeline is set. -/
def requiresVerified (f : VerifiedFlagSet) : Bool :=
  f.verifiedOnly || f.pipelineReport || f.proofReport

/-- Structured outcome returned by the canonical dispatch guard. -/
structure GuardedDispatchOutcome where
  exitCode      : Nat
  wroteOutput   : Bool
  artifactBytes : ByteSeq
  route         : Option VerifiedRoute
  deriving DecidableEq, Repr

/-- Canonical fail-closed dispatch guard (`verified_dispatch_guard.zed`):
    rejects BEFORE compiling or writing output whenever verification is requested on an
    unavailable target. -/
def guardDispatch (cap : TargetCap) (flags : VerifiedFlagSet)
    (verifiedBytes stdBytes : ByteSeq) : GuardedDispatchOutcome :=
  if requiresVerified flags then
    match cap with
    | .verifiedUnavailable =>
      { exitCode := 1, wroteOutput := false, artifactBytes := [], route := none }
    | .verifiedAvailable =>
      { exitCode := 0, wroteOutput := true, artifactBytes := verifiedBytes,
        route := some .routeVerifiedPipeline }
  else
    { exitCode := 0, wroteOutput := true, artifactBytes := stdBytes,
      route := some .routeStandardCompile }

/-- Structured fallback ledger recording fallback reasons (`opt.fallback_ledger`). -/
structure FallbackLedger where
  entries : List String
  deriving DecidableEq, Repr

/-- Status of a `pipeline_wire` compilation result. -/
inductive WireStatus where
  | verified
  | fallbackReason (reason : String)
  deriving DecidableEq, Repr

/-- Outcome of frontend check + elaboration + ZIR lowering (`pipeline_wire.zed`). -/
inductive ElabOutcome where
  | elabHardErr (msg : String)
  | elabFallback (reason : String)
  | elabOk (certsVerified : Nat) (obj : VerifiedObj)
  deriving DecidableEq, Repr

/-- Successful `pipeline_wire` compilation output. -/
structure WireResult where
  obj           : VerifiedObj
  status        : WireStatus
  ledger        : FallbackLedger
  certsVerified : Nat
  deriving DecidableEq, Repr

/-- Fail-closed `pipeline_wire` error taxonomy. -/
inductive WireError where
  | errFrontend (msg : String)
  | errVerifiedOnlyRejected (reason : String) (ledger : FallbackLedger)
  | errBackend (msg : String)
  deriving DecidableEq, Repr

/-- Executes fail-closed `--verified-only` rejection or recorded fallback with structured
    `FallbackLedger` telemetry (`handle_verified_fallback` in `pipeline_wire.zed`). -/
def handleVerifiedFallback (verifiedOnly : Bool) (reason : String) (ledger : FallbackLedger)
    (fallbackCompile : Unit → Except String VerifiedObj) : Except WireError WireResult :=
  if verifiedOnly then
    .error (.errVerifiedOnlyRejected reason ledger)
  else
    match fallbackCompile () with
    | .error msg => .error (.errBackend msg)
    | .ok obj =>
      .ok {
        obj           := obj
        status        := .fallbackReason reason
        ledger        := ledger
        certsVerified := 0
      }

/-- Full verified pipeline dispatch (`compile_loaded_workspace` in `pipeline_wire.zed`). -/
def compileVerifiedPipeline (verifiedOnly : Bool) (elabRes : ElabOutcome)
    (fallbackCompile : Unit → Except String VerifiedObj) : Except WireError WireResult :=
  match elabRes with
  | .elabHardErr msg => .error (.errFrontend msg)
  | .elabFallback reason =>
    handleVerifiedFallback verifiedOnly reason { entries := [reason] } fallbackCompile
  | .elabOk certs obj =>
    .ok {
      obj           := obj
      status        := .verified
      ledger        := { entries := [] }
      certsVerified := certs
    }

/-- Theorem 17: Dispatch guard fails closed BEFORE writing any output whenever any
    verification flag is set for an unavailable target. -/
theorem guardDispatch_fail_closed_unavailable (flags : VerifiedFlagSet)
    (rv rs : ByteSeq) (hReq : requiresVerified flags = true) :
    let out := guardDispatch .verifiedUnavailable flags rv rs
    out.exitCode = 1 ∧ out.wroteOutput = false ∧ out.artifactBytes = [] ∧ out.route = none := by
  simp [guardDispatch, hReq]

/-- Theorem 18: If `verifiedOnly = true` and `guardDispatch` writes output, the target
    MUST be `verifiedAvailable` and the route MUST be `routeVerifiedPipeline`. -/
theorem guardDispatch_verified_only_forces_verified_route (cap : TargetCap)
    (flags : VerifiedFlagSet) (rv rs : ByteSeq)
    (hVO : flags.verifiedOnly = true)
    (hWrote : (guardDispatch cap flags rv rs).wroteOutput = true) :
    cap = .verifiedAvailable ∧
    (guardDispatch cap flags rv rs).route = some .routeVerifiedPipeline ∧
    (guardDispatch cap flags rv rs).artifactBytes = rv := by
  have hReq : requiresVerified flags = true := by simp [requiresVerified, hVO]
  cases cap with
  | verifiedUnavailable =>
    simp [guardDispatch, hReq] at hWrote
  | verifiedAvailable =>
    simp [guardDispatch, hReq]

/-- Theorem 19: `handleVerifiedFallback` ALWAYS rejects under `--verified-only`, regardless
    of whether `fallbackCompile` would succeed or fail. -/
theorem handleVerifiedFallback_fail_closed (reason : String) (ledger : FallbackLedger)
    (fb : Unit → Except String VerifiedObj) :
    handleVerifiedFallback true reason ledger fb =
      .error (.errVerifiedOnlyRejected reason ledger) :=
  rfl

/-- Theorem 20: Under `--verified-only`, `compileVerifiedPipeline` rejects every
    `elabFallback` with `errVerifiedOnlyRejected` and its recorded `FallbackLedger`. -/
theorem compileVerifiedPipeline_verified_only_rejects_fallback (reason : String)
    (fb : Unit → Except String VerifiedObj) :
    compileVerifiedPipeline true (.elabFallback reason) fb =
      .error (.errVerifiedOnlyRejected reason { entries := [reason] }) :=
  rfl

/-- Theorem 21: Hard frontend errors NEVER fall back, even when `--verified-only` is false. -/
theorem compileVerifiedPipeline_hard_err_never_falls_back (verifiedOnly : Bool)
    (msg : String) (fb : Unit → Except String VerifiedObj) :
    compileVerifiedPipeline verifiedOnly (.elabHardErr msg) fb =
      .error (.errFrontend msg) :=
  rfl

/-- Theorem 22: Whenever `compileVerifiedPipeline` succeeds under `--verified-only`, the
    result is strictly `.verified` with an empty `FallbackLedger` and verified object from
    `elabOk` (fallback is provably impossible). -/
theorem compileVerifiedPipeline_verified_only_sound {elabRes : ElabOutcome}
    {fb : Unit → Except String VerifiedObj} {res : WireResult}
    (hOk : compileVerifiedPipeline true elabRes fb = .ok res) :
    res.status = .verified ∧
    res.ledger.entries = [] ∧
    ∃ certs obj, elabRes = .elabOk certs obj ∧ res.obj = obj ∧ res.certsVerified = certs := by
  cases elabRes with
  | elabHardErr msg => simp [compileVerifiedPipeline] at hOk
  | elabFallback reason => simp [compileVerifiedPipeline, handleVerifiedFallback] at hOk
  | elabOk certs obj =>
    simp only [compileVerifiedPipeline, Except.ok.injEq] at hOk
    subst hOk
    exact ⟨rfl, rfl, certs, obj, rfl, rfl, rfl⟩

/-! ============================================================================
    Part 4: C2 Real Static/Dynamic Coverage Conservation, Monotonicity & Gate
    ============================================================================ -/

/-- Static inventory of tracked non-test functions and `if`/`match` branches (`CoverInventory`). -/
structure CoverInventory where
  fnIds     : List Nat
  branchIds : List Nat
  deriving DecidableEq, Repr

/-- Dynamic coverage trace accumulated across executed tests (`CoverTrace`). -/
structure CoverTrace where
  visitedFns  : Nat → Bool
  hitBranches : Nat → Bool

/-- Empty dynamic coverage trace (nothing executed yet). -/
def traceEmpty : CoverTrace :=
  { visitedFns := fun _ => false, hitBranches := fun _ => false }

/-- Pointwise trace union (merging coverage from sequential test executions). -/
def traceUnion (t1 t2 : CoverTrace) : CoverTrace :=
  { visitedFns  := fun f => t1.visitedFns f || t2.visitedFns f
    hitBranches := fun b => t1.hitBranches b || t2.hitBranches b }

/-- Pointwise trace inclusion order `t1 ≤ t2`. -/
def traceLe (t1 t2 : CoverTrace) : Prop :=
  (∀ f, t1.visitedFns f = true → t2.visitedFns f = true) ∧
  (∀ b, t1.hitBranches b = true → t2.hitBranches b = true)

/-- Counts how many inventory IDs satisfy dynamic hit predicate `pred`. -/
def countHit (ids : List Nat) (pred : Nat → Bool) : Nat :=
  match ids with
  | []      => 0
  | x :: xs => (if pred x then 1 else 0) + countHit xs pred

/-- Collects unvisited inventory IDs in inventory order. -/
def unvisitedList (ids : List Nat) (pred : Nat → Bool) : List Nat :=
  match ids with
  | []      => []
  | x :: xs => if pred x then unvisitedList xs pred else x :: unvisitedList xs pred

/-- Integer floor percentage mirroring `finalize_cover_report` (`0` total ⇒ `100%`). -/
def pctFloor (hit total : Nat) : Nat :=
  if total == 0 then 100 else (hit * 100) / total

/-- Complete static/dynamic coverage report (`CoverReport` in `cover_runner.zed`). -/
structure CoverReport where
  totalFuncs      : Nat
  executedFuncs   : Nat
  unvisitedFuncs  : List Nat
  totalBranches   : Nat
  takenBranches   : Nat
  untakenBranches : Nat
  funcPct         : Nat
  branchPct       : Nat
  overallPct      : Nat
  deriving DecidableEq, Repr

/-- Finalizes a `CoverReport` from static `inv` and dynamic `tr` (`finalize_cover_report`). -/
def finalizeCoverReport (inv : CoverInventory) (tr : CoverTrace) : CoverReport :=
  let tf    := inv.fnIds.length
  let exec  := countHit inv.fnIds tr.visitedFns
  let unvis := unvisitedList inv.fnIds tr.visitedFns
  let tb    := inv.branchIds.length
  let taken := countHit inv.branchIds tr.hitBranches
  let fp    := pctFloor exec tf
  let bp    := pctFloor taken tb
  let op    := pctFloor (exec + taken) (tf + tb)
  { totalFuncs      := tf
    executedFuncs   := exec
    unvisitedFuncs  := unvis
    totalBranches   := tb
    takenBranches   := taken
    untakenBranches := tb - taken
    funcPct         := fp
    branchPct       := bp
    overallPct      := op }

/-- Accumulates dynamic traces across a suite of executed tests. -/
def runTestSuite (tr0 : CoverTrace) (testTraces : List CoverTrace) : CoverTrace :=
  testTraces.foldl traceUnion tr0

/-- Fail-closed `--min-coverage <0..100>` threshold check. -/
def checkMinCoverage (rep : CoverReport) (minCov : Nat) : Bool :=
  decide (minCov ≤ 100) && decide (rep.overallPct ≥ minCov)

/-- Theorem 23: `countHit` never exceeds inventory length. -/
theorem countHit_le_length (ids : List Nat) (pred : Nat → Bool) :
    countHit ids pred ≤ ids.length := by
  induction ids with
  | nil => simp [countHit]
  | cons x xs ih =>
    simp only [countHit, List.length_cons]
    cases pred x <;> simp <;> omega

/-- Theorem 24: Exact partition conservation `countHit + unvisitedList.length = ids.length`. -/
theorem countHit_add_unvisited_eq_length (ids : List Nat) (pred : Nat → Bool) :
    countHit ids pred + (unvisitedList ids pred).length = ids.length := by
  induction ids with
  | nil => simp [countHit, unvisitedList]
  | cons x xs ih =>
    simp only [countHit, unvisitedList, List.length_cons]
    cases pred x <;> simp only [↓reduceIte, Bool.false_eq_true, List.length_cons] <;> omega

/-- Theorem 25: `countHit` is monotone in the hit predicate. -/
theorem countHit_mono (ids : List Nat) (p1 p2 : Nat → Bool)
    (hLe : ∀ x, p1 x = true → p2 x = true) :
    countHit ids p1 ≤ countHit ids p2 := by
  induction ids with
  | nil => simp [countHit]
  | cons x xs ih =>
    simp only [countHit]
    cases h1 : p1 x
    · cases p2 x <;> simp <;> omega
    · have h2 : p2 x = true := hLe x h1
      simp [h2]
      omega

/-- Theorem 26: `unvisitedList.length` is antitone in the hit predicate. -/
theorem unvisitedList_antitone (ids : List Nat) (p1 p2 : Nat → Bool)
    (hLe : ∀ x, p1 x = true → p2 x = true) :
    (unvisitedList ids p2).length ≤ (unvisitedList ids p1).length := by
  have hc1 := countHit_add_unvisited_eq_length ids p1
  have hc2 := countHit_add_unvisited_eq_length ids p2
  have hm  := countHit_mono ids p1 p2 hLe
  omega

/-- Theorem 27: `pctFloor` is bounded above by `100` whenever `hit ≤ total`. -/
theorem pctFloor_le_100 {hit total : Nat} (hLe : hit ≤ total) :
    pctFloor hit total ≤ 100 := by
  unfold pctFloor
  cases htot : (total == 0)
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hPos : total > 0 := by
      cases total with
      | zero => simp at htot
      | succ k => exact Nat.succ_pos k
    exact (Nat.div_le_iff_le_mul_add_pred hPos).mpr (by
      have hmul : hit * 100 ≤ 100 * total := by
        rw [Nat.mul_comm 100 total]
        exact Nat.mul_le_mul_right 100 hLe
      omega)
  · simp

/-- Theorem 28: `pctFloor` is monotone in `hit` for fixed denominator `total`. -/
theorem pctFloor_mono {h1 h2 total : Nat} (hLe : h1 ≤ h2) :
    pctFloor h1 total ≤ pctFloor h2 total := by
  unfold pctFloor
  cases htot : (total == 0)
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact Nat.div_le_div_right (Nat.mul_le_mul_right 100 hLe)
  · simp

/-- Theorem 29: `finalizeCoverReport` satisfies exact partition conservation and 100% caps. -/
theorem finalizeCoverReport_conservation_and_bounds (inv : CoverInventory) (tr : CoverTrace) :
    let r := finalizeCoverReport inv tr
    r.executedFuncs + r.unvisitedFuncs.length = r.totalFuncs ∧
    r.takenBranches + r.untakenBranches = r.totalBranches ∧
    r.funcPct ≤ 100 ∧ r.branchPct ≤ 100 ∧ r.overallPct ≤ 100 := by
  dsimp only [finalizeCoverReport]
  have hfPart := countHit_add_unvisited_eq_length inv.fnIds tr.visitedFns
  have hfLe   := countHit_le_length inv.fnIds tr.visitedFns
  have hbLe   := countHit_le_length inv.branchIds tr.hitBranches
  refine ⟨hfPart, by omega, pctFloor_le_100 hfLe, pctFloor_le_100 hbLe, ?_⟩
  exact pctFloor_le_100 (Nat.add_le_add hfLe hbLe)

/-- Theorem 30 (C2 Real Coverage Monotonicity): Extending a trace (`traceLe tr1 tr2`) is
    monotone across executed functions, taken branches, and all three coverage percentages,
    and antitone across unvisited functions and untaken branches. -/
theorem finalizeCoverReport_mono (inv : CoverInventory) (tr1 tr2 : CoverTrace)
    (hLe : traceLe tr1 tr2) :
    let r1 := finalizeCoverReport inv tr1
    let r2 := finalizeCoverReport inv tr2
    r1.executedFuncs ≤ r2.executedFuncs ∧
    r2.unvisitedFuncs.length ≤ r1.unvisitedFuncs.length ∧
    r1.takenBranches ≤ r2.takenBranches ∧
    r2.untakenBranches ≤ r1.untakenBranches ∧
    r1.funcPct ≤ r2.funcPct ∧
    r1.branchPct ≤ r2.branchPct ∧
    r1.overallPct ≤ r2.overallPct := by
  dsimp only [finalizeCoverReport]
  rcases hLe with ⟨hFn, hBr⟩
  have hmF  := countHit_mono inv.fnIds tr1.visitedFns tr2.visitedFns hFn
  have haU  := unvisitedList_antitone inv.fnIds tr1.visitedFns tr2.visitedFns hFn
  have hmB  := countHit_mono inv.branchIds tr1.hitBranches tr2.hitBranches hBr
  have hbLe2 := countHit_le_length inv.branchIds tr2.hitBranches
  refine ⟨hmF, haU, hmB, by omega, pctFloor_mono hmF, pctFloor_mono hmB, ?_⟩
  exact pctFloor_mono (Nat.add_le_add hmF hmB)

/-- Helper: `traceLe` is reflexive and transitive, and `traceUnion` is an upper bound. -/
theorem traceLe_refl (t : CoverTrace) : traceLe t t :=
  ⟨fun _ h => h, fun _ h => h⟩

theorem traceLe_trans {t1 t2 t3 : CoverTrace}
    (h12 : traceLe t1 t2) (h23 : traceLe t2 t3) : traceLe t1 t3 :=
  ⟨fun f h => h23.1 f (h12.1 f h), fun b h => h23.2 b (h12.2 b h)⟩

theorem traceLe_union_left (t1 t2 : CoverTrace) : traceLe t1 (traceUnion t1 t2) :=
  ⟨fun f h => by simp [traceUnion, h], fun b h => by simp [traceUnion, h]⟩

theorem traceLe_union_right (t1 t2 : CoverTrace) : traceLe t2 (traceUnion t1 t2) :=
  ⟨fun f h => by simp [traceUnion, h], fun b h => by simp [traceUnion, h]⟩

/-- Theorem 31: `runTestSuite` monotonically extends the starting trace. -/
theorem traceLe_runTestSuite (tr0 : CoverTrace) (tests : List CoverTrace) :
    traceLe tr0 (runTestSuite tr0 tests) := by
  unfold runTestSuite
  induction tests generalizing tr0 with
  | nil => exact traceLe_refl tr0
  | cons t ts ih =>
    simp only [List.foldl_cons]
    exact traceLe_trans (traceLe_union_left tr0 t) (ih (traceUnion tr0 t))

/-- Theorem 32: Appending an additional passing test `extra` monotonically extends coverage
    across all counts, percentages, and `--min-coverage` gate decisions. -/
theorem coverage_monotone_adding_test (inv : CoverInventory) (tr0 : CoverTrace)
    (tests : List CoverTrace) (extra : CoverTrace) (minCov : Nat) :
    let rBefore := finalizeCoverReport inv (runTestSuite tr0 tests)
    let rAfter  := finalizeCoverReport inv (runTestSuite tr0 (tests ++ [extra]))
    rBefore.executedFuncs ≤ rAfter.executedFuncs ∧
    rBefore.takenBranches ≤ rAfter.takenBranches ∧
    rBefore.funcPct ≤ rAfter.funcPct ∧
    rBefore.branchPct ≤ rAfter.branchPct ∧
    rBefore.overallPct ≤ rAfter.overallPct ∧
    (checkMinCoverage rBefore minCov = true → checkMinCoverage rAfter minCov = true) := by
  have hStep : runTestSuite tr0 (tests ++ [extra]) = traceUnion (runTestSuite tr0 tests) extra := by
    simp [runTestSuite, List.foldl_append]
  have hLe : traceLe (runTestSuite tr0 tests) (runTestSuite tr0 (tests ++ [extra])) := by
    rw [hStep]
    exact traceLe_union_left _ _
  have hMono := finalizeCoverReport_mono inv _ _ hLe
  refine ⟨hMono.1, hMono.2.2.1, hMono.2.2.2.2.1, hMono.2.2.2.2.2.1, hMono.2.2.2.2.2.2, ?_⟩
  intro hPass
  unfold checkMinCoverage at hPass ⊢
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hPass ⊢
  exact ⟨hPass.1, Nat.le_trans hPass.2 hMono.2.2.2.2.2.2⟩

/-- Theorem 33: `checkMinCoverage` is antitone in the threshold and fails closed for
    `minCov > 100` or `overallPct < minCov`. -/
theorem checkMinCoverage_threshold_laws (rep : CoverReport) (m1 m2 : Nat) :
    (m1 ≤ m2 → checkMinCoverage rep m2 = true → checkMinCoverage rep m1 = true) ∧
    (m1 > 100 → checkMinCoverage rep m1 = false) ∧
    (rep.overallPct < m1 → checkMinCoverage rep m1 = false) := by
  refine ⟨?_, ?_, ?_⟩
  · intro hle hpass
    unfold checkMinCoverage at hpass ⊢
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hpass ⊢
    exact ⟨Nat.le_trans hle hpass.1, Nat.le_trans hle hpass.2⟩
  · intro hgt
    unfold checkMinCoverage
    have hF : decide (m1 ≤ 100) = false := decide_eq_false (Nat.not_le.mpr hgt)
    simp [hF]
  · intro hlt
    unfold checkMinCoverage
    have hF : decide (rep.overallPct ≥ m1) = false := decide_eq_false (Nat.not_le.mpr hlt)
    simp [hF]

/-- Theorem 34: On an empty trace with non-empty inventory, real coverage is `0%` and
    fails closed against any positive `--min-coverage` threshold (`minCov ≥ 1`). -/
theorem emptyTrace_zero_coverage_fails_positive_min (inv : CoverInventory)
    (hNonEmpty : inv.fnIds.length + inv.branchIds.length > 0) (minCov : Nat) (hMin : minCov ≥ 1) :
    (finalizeCoverReport inv traceEmpty).overallPct = 0 ∧
    checkMinCoverage (finalizeCoverReport inv traceEmpty) minCov = false := by
  have hCountZero : ∀ ids : List Nat, countHit ids (fun _ => false) = 0 := by
    intro ids
    induction ids with
    | nil => rfl
    | cons _ xs ih => simp [countHit, ih]
  have hTotNe : (inv.fnIds.length + inv.branchIds.length == 0) = false := by
    cases hsum : (inv.fnIds.length + inv.branchIds.length) with
    | zero => omega
    | succ _ => rfl
  have hOvZero : (finalizeCoverReport inv traceEmpty).overallPct = 0 := by
    simp [finalizeCoverReport, traceEmpty, hCountZero, pctFloor, hTotNe]
  refine ⟨hOvZero, ?_⟩
  have hLaws := checkMinCoverage_threshold_laws (finalizeCoverReport inv traceEmpty) minCov minCov
  exact hLaws.2.2 (by omega)

/-! ============================================================================
    Part 5: Master C1 + C2 End-to-End Composition Theorem
    ============================================================================ -/

/-- Theorem 35 (Master Composition): End-to-end C1 + C2 Soundness combining:
    1. Canonical snapshot framing injectivity & collision-resistant digest binding;
    2. Full TOCTOU immunity against arbitrary post-verify filesystem mutations;
    3. Fail-closed `--verified-only` target dispatch & pipeline fallback rejection;
    4. Real coverage partition conservation, 100% cap, test-suite monotonicity, and
       fail-closed `--min-coverage` enforcement. -/
theorem codex_c1_c2_single_snapshot_build_sound {Digest : Type}
    (H : ByteSeq → Digest)
    (hCR : ∀ a b, H a = H b → a = b)
    (compileSnap : SourceSnapshot → Except String (VerifiedObj × Nat))
    (linkExec : NativeX64Unit → ByteSeq)
    (fs0 fs1 fs2 : Filesystem)
    (entry : ModId) (order : List ModId) (opts : BuildCliOpts)
    (constSpec execAuditOk objHdrOk : Bool)
    (out : NativeBuildOutput Digest)
    (hBuild : singleSnapshotBuild H compileSnap linkExec fs0 fs1 entry order opts constSpec execAuditOk objHdrOk = .ok out)
    (elabRes : ElabOutcome) (fb : Unit → Except String VerifiedObj) (wRes : WireResult)
    (hWire : compileVerifiedPipeline true elabRes fb = .ok wRes)
    (inv : CoverInventory) (tr0 : CoverTrace) (tests : List CoverTrace) (extra : CoverTrace)
    (minCov : Nat) :
    -- (C1a) TOCTOU immunity across arbitrary post-verify filesystem mutations:
    singleSnapshotBuild H compileSnap linkExec fs0 fs1 entry order opts constSpec execAuditOk objHdrOk =
      singleSnapshotBuild H compileSnap linkExec fs0 fs2 entry order opts constSpec execAuditOk objHdrOk ∧
    -- (C1b) Output digest & snapshot digest strictly bound to initial snapshot `fs0`:
    out.sourceSnapshotDigest = snapshotDigest H (captureSnapshot fs0 entry order) ∧
    out.outDigest = H out.outBytes ∧
    -- (C1c) Snapshot digest injectivity:
    (∀ s1 s2, snapshotDigest H s1 = snapshotDigest H s2 → s1 = s2) ∧
    -- (C1d) `--verified-only` guarantees verified status & empty fallback ledger:
    wRes.status = .verified ∧ wRes.ledger.entries = [] ∧
    -- (C2) Coverage monotonicity & `--min-coverage` preservation when adding a passing test:
    (finalizeCoverReport inv (runTestSuite tr0 tests)).overallPct ≤
      (finalizeCoverReport inv (runTestSuite tr0 (tests ++ [extra]))).overallPct ∧
    (checkMinCoverage (finalizeCoverReport inv (runTestSuite tr0 tests)) minCov = true →
      checkMinCoverage (finalizeCoverReport inv (runTestSuite tr0 (tests ++ [extra]))) minCov = true) := by
  have hToctou := singleSnapshotBuild_toctou_immune H compileSnap linkExec fs0 fs1 fs2
    entry order opts constSpec execAuditOk objHdrOk
  have hBound := singleSnapshotBuild_digest_bound_to_initial_fs H compileSnap linkExec fs0 fs1
    entry order opts constSpec execAuditOk objHdrOk out hBuild
  have hWireSound := compileVerifiedPipeline_verified_only_sound hWire
  have hCovMono := coverage_monotone_adding_test inv tr0 tests extra minCov
  exact ⟨hToctou, hBound.1, hBound.2, fun _ _ h => snapshotDigest_injective_of_cr H hCR h,
    hWireSound.1, hWireSound.2.1, hCovMono.2.2.2.2.1, hCovMono.2.2.2.2.2⟩

/-! ============================================================================
    Part 6: Negative-Control Counterexample & Impossibility Theorems
    ============================================================================ -/

/-- Buggy two-read TOCTOU build model: verifies `fs0`, then re-reads `fs1` from disk at
    link time instead of linking the verified object from the single snapshot. -/
def buggyTwoReadBuild (fs0 fs1 : Filesystem) (entry : ModId) (order : List ModId)
    (verifySnap : SourceSnapshot → Bool) : Except String ByteSeq :=
  let snap0 := captureSnapshot fs0 entry order
  if !verifySnap snap0 then
    .error "verification failed"
  else
    let snap1 := captureSnapshot fs1 entry order
    .ok (encodeSnapshot snap1)

/-- Theorem 36 (Negative Control — C1 Two-Read TOCTOU Tampering):
    Concrete witness where `fs0` passes verification, an adversary mutates module `0` in `fs1`
    between verify and link, and `buggyTwoReadBuild` emits unverified tampered bytes that
    differ from `fs0` — proving the exact TOCTOU bug class eliminated by Theorem 14. -/
theorem neg_ctrl_two_read_toctou_vulnerable :
    let fs0 : Filesystem := fun m => if m == 0 then some [10, 20] else none
    let fs1 : Filesystem := fun m => if m == 0 then some [99, 99] else none
    let verifySnap : SourceSnapshot → Bool := fun s => s == captureSnapshot fs0 0 [0]
    buggyTwoReadBuild fs0 fs1 0 [0] verifySnap ≠
      buggyTwoReadBuild fs0 fs0 0 [0] verifySnap := by
  dsimp only
  intro h
  simp [buggyTwoReadBuild, captureSnapshot, encodeSnapshot, encodeEntries, encodeEntry,
    SNAPSHOT_DOMAIN_TAG, TAG_PRESENT] at h

/-- Buggy unframed raw concatenation of module bytes (omitting length prefixes & presence tags). -/
def buggyUnframedEncode (entries : List SnapshotEntry) : ByteSeq :=
  entries.foldr (fun e acc => (e.content.getD []) ++ acc) []

/-- Theorem 37 (Negative Control — C1 Unframed Concatenation & Missing-vs-Empty Collisions):
    Unframed concatenation collides on BOTH:
    (a) `[some [1, 2], some [3]]` vs `[some [1], some [2, 3]]` (boundary split), and
    (b) `[none]` vs `[some []]` (missing module vs empty file),
    whereas canonical `encodeSnapshot` strictly separates both pairs. -/
theorem neg_ctrl_unframed_concat_collisions :
    let eSplitA : List SnapshotEntry := [{ modId := 0, content := some [1, 2] }, { modId := 1, content := some [3] }]
    let eSplitB : List SnapshotEntry := [{ modId := 0, content := some [1] }, { modId := 1, content := some [2, 3] }]
    let eMiss   : List SnapshotEntry := [{ modId := 0, content := none }]
    let eEmpty  : List SnapshotEntry := [{ modId := 0, content := some [] }]
    buggyUnframedEncode eSplitA = buggyUnframedEncode eSplitB ∧
    buggyUnframedEncode eMiss = buggyUnframedEncode eEmpty ∧
    encodeSnapshot { entryMod := 0, entries := eSplitA } ≠
      encodeSnapshot { entryMod := 0, entries := eSplitB } ∧
    encodeSnapshot { entryMod := 0, entries := eMiss } ≠
      encodeSnapshot { entryMod := 0, entries := eEmpty } := by
  decide

/-- Buggy pipeline that ignores `verifiedOnly` on fallback. -/
def buggyUnguardedPipeline (_verifiedOnly : Bool) (elabRes : ElabOutcome)
    (fb : Unit → Except String VerifiedObj) : Except WireError WireResult :=
  compileVerifiedPipeline false elabRes fb

/-- Theorem 38 (Negative Control — C1 Unguarded `--verified-only` Fallback Leak):
    Ignoring `verifiedOnly` allows an `elabFallback` to return `.ok` with `status = .fallbackReason`,
    whereas `compileVerifiedPipeline true` fails closed with `.error (.errVerifiedOnlyRejected ...)`. -/
theorem neg_ctrl_unguarded_verified_only_leaks_fallback :
    let dummyObj : VerifiedObj :=
      { rawBytes := [0x7F, 0x45, 0x4C, 0x46], headerValid := true, isEtRel := true,
        hasDwarf := false, unit := some { code := [0xC3], rodata := [], instCount := 1 } }
    let fb : Unit → Except String VerifiedObj := fun () => .ok dummyObj
    (∃ res, buggyUnguardedPipeline true (.elabFallback "unlowered loop") fb = .ok res ∧
            res.status = .fallbackReason "unlowered loop") ∧
    compileVerifiedPipeline true (.elabFallback "unlowered loop") fb =
      .error (.errVerifiedOnlyRejected "unlowered loop" { entries := ["unlowered loop"] }) := by
  refine ⟨⟨_, rfl, rfl⟩, rfl⟩

/-- Buggy target dispatcher that skips the `verifiedUnavailable` guard. -/
def buggyUnguardedDispatch (_cap : TargetCap) (_flags : VerifiedFlagSet)
    (stdBytes : ByteSeq) : GuardedDispatchOutcome :=
  { exitCode := 0, wroteOutput := true, artifactBytes := stdBytes,
    route := some .routeStandardCompile }

/-- Theorem 39 (Negative Control — C1 Unguarded Target Dispatch Writes Unverified Output):
    Skipping the target availability check under `--verified-only` writes unverified bytes
    (`wroteOutput = true`), whereas `guardDispatch` fails closed (`wroteOutput = false`, `[]`). -/
theorem neg_ctrl_unguarded_target_dispatch_writes :
    let flags : VerifiedFlagSet :=
      { verifiedOnly := true, pipelineReport := false, proofReport := false }
    (buggyUnguardedDispatch .verifiedUnavailable flags [1, 2, 3]).wroteOutput = true ∧
    (guardDispatch .verifiedUnavailable flags [9] [1, 2, 3]).wroteOutput = false ∧
    (guardDispatch .verifiedUnavailable flags [9] [1, 2, 3]).artifactBytes = [] := by
  decide

/-- Buggy constant-100% coverage stub that ignores the dynamic execution trace. -/
def buggyStub100CoverReport (inv : CoverInventory) (_tr : CoverTrace) : CoverReport :=
  { totalFuncs      := inv.fnIds.length
    executedFuncs   := inv.fnIds.length
    unvisitedFuncs  := []
    totalBranches   := inv.branchIds.length
    takenBranches   := inv.branchIds.length
    untakenBranches := 0
    funcPct         := 100
    branchPct       := 100
    overallPct      := 100 }

/-- Theorem 40 (Negative Control — C2 Fake 100% Stub Masks Unvisited Functions):
    On a non-empty inventory with an empty execution trace, `buggyStub100CoverReport` falsely
    passes `--min-coverage 95`, whereas `finalizeCoverReport` reports `0%` and rejects. -/
theorem neg_ctrl_stub_100pct_coverage_misses_unvisited :
    let inv : CoverInventory := { fnIds := [1, 2, 3], branchIds := [10, 11] }
    checkMinCoverage (buggyStub100CoverReport inv traceEmpty) 95 = true ∧
    (finalizeCoverReport inv traceEmpty).overallPct = 0 ∧
    checkMinCoverage (finalizeCoverReport inv traceEmpty) 95 = false := by
  decide

/-- Buggy non-monotone test runner that overwrites the previous trace instead of unioning. -/
def buggyOverwriteTestSuite (tr0 : CoverTrace) (tests : List CoverTrace) : CoverTrace :=
  tests.foldl (fun _ next => next) tr0

/-- Theorem 41 (Negative Control — C2 Overwriting Trace Violates Coverage Monotonicity):
    Replacing `traceUnion` with trace overwrite causes adding a second test to DROP coverage
    from `100%` to `0%`, whereas `runTestSuite` preserves `100%` monotonicity. -/
theorem neg_ctrl_overwrite_trace_violates_monotonicity :
    let inv : CoverInventory := { fnIds := [1], branchIds := [] }
    let t1  : CoverTrace := { visitedFns := fun f => f == 1, hitBranches := fun _ => false }
    let t2  : CoverTrace := traceEmpty
    (finalizeCoverReport inv (buggyOverwriteTestSuite traceEmpty [t1])).overallPct = 100 ∧
    (finalizeCoverReport inv (buggyOverwriteTestSuite traceEmpty [t1, t2])).overallPct = 0 ∧
    (finalizeCoverReport inv (runTestSuite traceEmpty [t1])).overallPct = 100 ∧
    (finalizeCoverReport inv (runTestSuite traceEmpty [t1, t2])).overallPct = 100 := by
  decide

/-! ============================================================================
    Part 7: Zero-Trust Kernel Dependency Audit (`#print axioms` on EVERY Theorem)
    ============================================================================ -/

#print axioms list_append_eq_of_length_eq
#print axioms encodeEntry_missing_ne_present_empty
#print axioms encodeEntry_prefix_free
#print axioms encodeEntry_injective
#print axioms encodeEntries_injective_of_length_eq
#print axioms encodeSnapshot_injective
#print axioms snapshotDigest_injective_of_cr
#print axioms encodeSnapshot_entryMod_sensitive
#print axioms encodeSnapshot_entry_sensitive
#print axioms extractVerifiedUnit_sound
#print axioms auditNativeArtifact_rejects_over_budget
#print axioms auditNativeArtifact_rejects_dwarf_when_stripped
#print axioms linkVerifiedObjArtifact_binds_digests
#print axioms linkVerifiedObjArtifact_reloc_preserves_obj
#print axioms singleSnapshotBuild_toctou_immune
#print axioms singleSnapshotBuild_digest_bound_to_initial_fs
#print axioms singleSnapshotBuild_same_digest_same_snapshot
#print axioms guardDispatch_fail_closed_unavailable
#print axioms guardDispatch_verified_only_forces_verified_route
#print axioms handleVerifiedFallback_fail_closed
#print axioms compileVerifiedPipeline_verified_only_rejects_fallback
#print axioms compileVerifiedPipeline_hard_err_never_falls_back
#print axioms compileVerifiedPipeline_verified_only_sound
#print axioms countHit_le_length
#print axioms countHit_add_unvisited_eq_length
#print axioms countHit_mono
#print axioms unvisitedList_antitone
#print axioms pctFloor_le_100
#print axioms pctFloor_mono
#print axioms finalizeCoverReport_conservation_and_bounds
#print axioms finalizeCoverReport_mono
#print axioms traceLe_refl
#print axioms traceLe_trans
#print axioms traceLe_union_left
#print axioms traceLe_union_right
#print axioms traceLe_runTestSuite
#print axioms coverage_monotone_adding_test
#print axioms checkMinCoverage_threshold_laws
#print axioms emptyTrace_zero_coverage_fails_positive_min
#print axioms codex_c1_c2_single_snapshot_build_sound
#print axioms neg_ctrl_two_read_toctou_vulnerable
#print axioms neg_ctrl_unframed_concat_collisions
#print axioms neg_ctrl_unguarded_verified_only_leaks_fallback
#print axioms neg_ctrl_unguarded_target_dispatch_writes
#print axioms neg_ctrl_stub_100pct_coverage_misses_unvisited
#print axioms neg_ctrl_overwrite_trace_violates_monotonicity

end ZedVerify.CodexC1C2SingleSnapshotBuildSound
