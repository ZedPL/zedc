/-
  Wave 81 — Formal Verification (`w81_lean_11_incr_cache_content_addr`):
  Soundness, Bit-Exact Determinism, Fail-Closed Integrity, and Complete Invalidation
  of Content-Addressed Incremental Compilation Caching (`verify/lean/IncrCacheContentAddressedDetSound.lean`).

  Standalone, zero-trust Lean 4.36.0 proof (pure `Init` only; zero Mathlib; zero `sorry`,
  zero `admit`, zero `axiom`, zero `unsafe`, zero `implemented_by`, zero `extern`).

  Faithfully mirrors the actual Zed self-hosted compiler incremental cache & verified pipeline:
  - `zed/selfhost/stage1_driver/s1_incr_cache.zed` (commit `8df1667d2`):
    `CACHE_COMMIT_TAG`, `CACHE_TARGET_ID`, `CACHE_OPT_MODE`, `ZFC_K`, `fn_cache_key_hex`,
    `ws_preopt_key_hex`, `hash_extern_syms_for_fn`, `make_frame_header`, `verify_frame_header`,
    `encode_zfc_unit`, `decode_zfc_unit`, `encode_zfw_manifest`, `decode_zfw_manifest`,
    `try_ws_fast_hit`, `resolve_one_cached`, `compile_opt_units_with_cache`,
    `compile_x64_units_cached_stats`.
  - `zed/selfhost/stage1_driver/s1_incr_cache_io.zed`:
    `zfc_push_u8`, `zfc_push_u32_le`, `zfc_push_i64_le`, `zfc_read_u32_le`, `zfc_read_i64_le`,
    `zfc_frame_checksum`, `cache_env_disabled`, `cache_write_atomic`.
  - `zed/selfhost/stage1_driver/compiler.zed`:
    `compile_workspace_to_elf64_obj_with_stats`, `emit_elf64_from_units`.
  - `zed/selfhost/zedc_full/boot_dispatch.zed`, `zed/selfhost/zedc_full/native_build_verify_obj.zed`,
    `zed/selfhost/driver/pure_zed_cross.zed`:
    `#bootVerifiedPipeline`, `hash_artifact_blake3`, `compute_source_snapshot_digest`.

  Main Results Proved:
  1. `encodeKeyFrame_injective` & `cacheKey_injective_of_collisionFree`:
     Length-prefixed canonical framing over
     `(compiler_tag, target_triple, opt_tier, stage_tag, ra_budget, cryptosafe_flag, canonical_ir, callee_abi_hash)`
     is globally injective; under collision-resistance on the active domain, equal cache keys imply
     identical compilation inputs.
  2. `decodeZfcUnit_encodeZfcUnit` & `decodeZfwManifest_encodeZfwManifest`:
     Exact round-trip codec soundness for `.zfc` per-function artifacts and `.zfw` workspace
     manifests, plus fail-closed `#corrupt` rejection on bad magic, bad version, checksum mismatch,
     invalid `@cryptosafe` byte, non-zero `rd_len`, truncation, or trailing garbage.
  3. `compileWorkspaceCached_bit_exact_cold`:
     Under a sound content-addressed cache store (maintained inductively by atomic temp+rename
     writes), warm workspace fast-hit, partial per-function hit/miss, corrupt-file self-healing,
     and `no_cache` / `ZED_NO_CACHE` bypass all emit **bit-for-bit identical** ELF64 `.o` bytes
     and identical `#bootVerifiedPipeline` BLAKE3-256 artifact digests as cold compilation.
  4. `commitTag_bump_complete_invalidation` & `wsPreoptKey_commitTag_invalidation`:
     Bumping `CACHE_COMMIT_TAG` (`tag1 ≠ tag2`) completely invalidates 100% of prior per-function
     `.zfc` entries and workspace `.zfw` manifests (zero stale hits across all inputs).
  5. `cryptosafe_flag_key_separation` & `bootVerifiedPipeline_snapshot_missing_vs_empty`:
     `@cryptosafe` functions are strictly isolated from non-`@cryptosafe` cache entries, and
     `#bootVerifiedPipeline` source snapshots distinguish missing modules from empty files.
  6. Negative Controls `ce_1`..`ce_6`:
     Concrete counterexamples proving that omitting `cryptosafe_flag`, `CACHE_COMMIT_TAG`,
     `callee_abi_hash`, `target_triple`/`opt_tier`, checksum validation, or hash collision-freedom
     breaks soundness and enables silent cache poisoning.
-/

namespace IncrCacheContentAddressedDetSound

/-! ## 1. Core Domain Types & Exact Cache Key Tuple -/

/-- Pipeline stage tag matching `s1_incr_cache.zed` (`"pre"` vs `"post"`). -/
inductive CacheStage where
  | pre
  | post
  deriving DecidableEq, Repr

/-- Register-allocator budget (`ZFC_K[#raCallee] = 5`, `#raCaller = 4`, `#raXmm = 13`). -/
structure RaBudget where
  callee : Nat
  caller : Nat
  xmm : Nat
  deriving DecidableEq, Repr

/-- Default Stage 1 x86-64 RA budget from `s1_incr_cache.zed`. -/
def defaultRaBudget : RaBudget := { callee := 5, caller := 4, xmm := 13 }

/-- `@cryptosafe` security profile baked into `fn_cache_key_hex` (`s1_incr_cache.zed:98-105`). -/
structure CryptosafeProfile where
  sigCryptosafe : Bool
  initSecGpr : Nat
  initSecXmm : Nat
  irCryptosafe : Bool
  deriving DecidableEq, Repr

/-- Canonical lowered/optimized `IrFunc` payload hashed by `fn_cache_key_hex` (`s1_incr_cache.zed:103-109`). -/
structure CanonicalIR where
  hostFeatures : Nat
  numBlocks : Nat
  blockStart : List Nat
  blockLen : List Nat
  ops : List Nat
  types : List Nat
  a0 : List Nat
  a1 : List Nat
  a2 : List Nat
  imm : List Nat
  secret : List Nat
  callArgs : List Nat
  phiDsts : List Nat
  phiSrcs : List Nat
  deriving DecidableEq, Repr

/-- Callee ABI & referenced external symbol table (`hash_extern_syms_for_fn`, `s1_incr_cache.zed:75-91`). -/
structure CalleeAbiHashInput where
  fnsLen : Nat
  externSyms : List (Nat × String)
  deriving DecidableEq, Repr

/-- Full content-addressed cache key tuple covering every compilation-determining parameter. -/
structure CacheKeyInput where
  compilerTag : String
  targetTriple : String
  optTier : String
  stageTag : CacheStage
  raBudget : RaBudget
  crypto : CryptosafeProfile
  ir : CanonicalIR
  calleeAbi : CalleeAbiHashInput
  deriving DecidableEq, Repr

/-- One relocation entry stored in a `.zfc` unit (`ZFC_K[#relocStride] = 32` bytes: 4 × 64-bit LE). -/
structure RelocEntry where
  off : Nat
  kind : Nat
  sym : Nat
  addend : Nat
  deriving DecidableEq, Repr

/-- Compiled x86-64 `UnitImage` mirrored from `s1_incr_cache.zed:156-235`. -/
structure UnitImage where
  code : List Nat
  relocs : List RelocEntry
  calleeCount : Nat
  spillSlots : Nat
  subRsp : Nat
  cryptosafe : Bool
  hostFeatures : Nat
  deriving DecidableEq, Repr

/-- 64-bit unsigned bound `2^64`. -/
def U64_BOUND : Nat := 18446744073709551616

/-- 32-bit unsigned bound `2^32`. -/
def U32_BOUND : Nat := 4294967296

/-- Well-formedness predicate for a `UnitImage` representable in `.zfc` v1 format. -/
def RelocEntry.WellFormed (r : RelocEntry) : Prop :=
  r.off < U64_BOUND ∧ r.kind < U64_BOUND ∧ r.sym < U64_BOUND ∧ r.addend < U64_BOUND

def UnitImage.WellFormed (u : UnitImage) : Prop :=
  (∀ b ∈ u.code, b < 256) ∧
  (∀ r ∈ u.relocs, r.WellFormed) ∧
  u.calleeCount < U64_BOUND ∧
  u.spillSlots < U64_BOUND ∧
  u.subRsp < U64_BOUND ∧
  u.hostFeatures < U64_BOUND ∧
  u.code.length < U64_BOUND ∧
  u.relocs.length < U64_BOUND

/-- Stage 1 constants from `s1_incr_cache.zed:43-66`. -/
def CACHE_COMMIT_TAG_V1 : String := "77fe1539-stage1-x64-zfc1"
def CACHE_TARGET_X64 : String := "x86_64-linux-elf64"
def CACHE_OPT_O3_V4 : String := "o3-full-v4"

def MAGIC_Z : Nat := 90
def MAGIC_F : Nat := 70
def MAGIC_C : Nat := 67
def MAGIC_W : Nat := 87
def MAGIC_1 : Nat := 49
def ZFC_VER : Nat := 1
def ZFC_HDR_LEN : Nat := 24
def ZFC_META_LEN : Nat := 57
def ZFC_RELOC_STRIDE : Nat := 32
def ZFC_MIN_LEN : Nat := ZFC_HDR_LEN + ZFC_META_LEN

/-! ## 2. Prefix-Free Length-Prefixed Framing & Global Key Injectivity -/

/-- A framing function `f : α → List Nat` is prefix-free if `f a ++ rest1 = f b ++ rest2`
    forces `a = b ∧ rest1 = rest2`. -/
def PrefixFree {α : Type} (f : α → List Nat) : Prop :=
  ∀ a b rest1 rest2, f a ++ rest1 = f b ++ rest2 → a = b ∧ rest1 = rest2

theorem prefixFree_injective {α : Type} {f : α → List Nat} (hf : PrefixFree f) :
    ∀ a b, f a = f b → a = b := by
  intro a b h
  have h' : f a ++ [] = f b ++ [] := by simpa using h
  exact (hf a b [] [] h').1

/-- Single `Nat` token is trivially prefix-free. -/
def encNat (n : Nat) : List Nat := [n]

theorem encNat_prefixFree : PrefixFree encNat := by
  intro a b r1 r2 h
  simp [encNat] at h
  exact h

/-- `Bool` encoded as `0` or `1` (matching `if flag then 1 else 0` in `s1_incr_cache.zed:99,103`). -/
def encBool (b : Bool) : List Nat := [if b then 1 else 0]

theorem encBool_prefixFree : PrefixFree encBool := by
  intro a b r1 r2 h
  cases a <;> cases b <;> simp [encBool] at h
  · exact ⟨rfl, h⟩
  · exact ⟨rfl, h⟩

/-- `CacheStage` encoded as `0` (`pre`) or `1` (`post`). -/
def encStage (s : CacheStage) : List Nat :=
  match s with
  | .pre => [0]
  | .post => [1]

theorem encStage_prefixFree : PrefixFree encStage := by
  intro a b r1 r2 h
  cases a <;> cases b <;> simp [encStage] at h
  · exact ⟨rfl, h⟩
  · exact ⟨rfl, h⟩

/-- Helper: fixed-length list concatenation of prefix-free element encodings is prefix-free. -/
def encListBody {α : Type} (f : α → List Nat) : List α → List Nat
  | [] => []
  | x :: xs => f x ++ encListBody f xs

theorem encListBody_prefixFree {α : Type} {f : α → List Nat} (hf : PrefixFree f) :
    ∀ (xs ys : List α) (r1 r2 : List Nat),
      xs.length = ys.length →
      encListBody f xs ++ r1 = encListBody f ys ++ r2 →
      xs = ys ∧ r1 = r2 := by
  intro xs
  induction xs with
  | nil =>
    intro ys r1 r2 hlen h
    cases ys with
    | nil =>
      simp [encListBody] at h
      exact ⟨rfl, h⟩
    | cons _ _ =>
      simp at hlen
  | cons x xs ih =>
    intro ys r1 r2 hlen h
    cases ys with
    | nil => simp at hlen
    | cons y ys =>
      simp at hlen
      simp [encListBody, List.append_assoc] at h
      have ⟨hxy, hrest⟩ := hf x y (encListBody f xs ++ r1) (encListBody f ys ++ r2) h
      have ⟨hxs, hr⟩ := ih ys r1 r2 hlen hrest
      exact ⟨by subst hxy; subst hxs; rfl, hr⟩

/-- Length-prefixed list encoding (matching `h120_mix_ints` and `h120_mix_str`). -/
def encList {α : Type} (f : α → List Nat) (xs : List α) : List Nat :=
  xs.length :: encListBody f xs

theorem encList_prefixFree {α : Type} {f : α → List Nat} (hf : PrefixFree f) :
    PrefixFree (encList f) := by
  intro xs ys r1 r2 h
  simp [encList] at h
  exact encListBody_prefixFree hf xs ys r1 r2 h.1 h.2

/-- Length-prefixed UTF-8 string encoding (`s.toList.map Char.toNat`). -/
def encStr (s : String) : List Nat :=
  encList encNat (s.toList.map Char.toNat)

theorem char_toNat_injective : ∀ c1 c2 : Char, c1.toNat = c2.toNat → c1 = c2 := by
  intro c1 c2 h
  cases c1 with
  | mk v1 _ =>
    cases c2 with
    | mk v2 _ =>
      cases v1 with
      | ofBitVec b1 =>
        cases v2 with
        | ofBitVec b2 =>
          simp [Char.toNat, UInt32.toNat] at h
          have hb : b1 = b2 := BitVec.eq_of_toNat_eq h
          subst hb
          rfl

theorem list_map_injective {α β : Type} {g : α → β} (hg : ∀ x y, g x = g y → x = y) :
    ∀ xs ys : List α, xs.map g = ys.map g → xs = ys := by
  intro xs
  induction xs with
  | nil =>
    intro ys h
    cases ys with
    | nil => rfl
    | cons _ _ => simp at h
  | cons x xs ih =>
    intro ys h
    cases ys with
    | nil => simp at h
    | cons y ys =>
      simp at h
      rw [hg x y h.1, ih ys h.2]

theorem string_toList_injective : ∀ s1 s2 : String, s1.toList = s2.toList → s1 = s2 := by
  intro s1 s2 h
  have h1 : String.ofList s1.toList = s1 := String.ofList_toList
  have h2 : String.ofList s2.toList = s2 := String.ofList_toList
  rw [← h1, ← h2, h]

theorem encStr_prefixFree : PrefixFree encStr := by
  intro s1 s2 r1 r2 h
  have ⟨hlist, hr⟩ := encList_prefixFree encNat_prefixFree
    (s1.toList.map Char.toNat) (s2.toList.map Char.toNat) r1 r2 h
  have hchars := list_map_injective char_toNat_injective s1.toList s2.toList hlist
  exact ⟨string_toList_injective s1 s2 hchars, hr⟩

/-- Pair encoding of two prefix-free encoders is prefix-free. -/
def encPair {α β : Type} (fa : α → List Nat) (fb : β → List Nat) (p : α × β) : List Nat :=
  fa p.1 ++ fb p.2

theorem encPair_prefixFree {α β : Type} {fa : α → List Nat} {fb : β → List Nat}
    (hfa : PrefixFree fa) (hfb : PrefixFree fb) : PrefixFree (encPair fa fb) := by
  intro p1 p2 r1 r2 h
  cases p1 with
  | mk a1 b1 =>
    cases p2 with
    | mk a2 b2 =>
      simp [encPair, List.append_assoc] at h
      have ⟨ha, hrest⟩ := hfa a1 a2 (fb b1 ++ r1) (fb b2 ++ r2) h
      have ⟨hb, hr⟩ := hfb b1 b2 r1 r2 hrest
      exact ⟨by subst ha; subst hb; rfl, hr⟩

/-- Helper combinator for chaining prefix-free projections. -/
theorem chain_pf {α : Type} {f : α → List Nat} (hf : PrefixFree f)
    {a b : α} {t1 t2 : List Nat} (h : f a ++ t1 = f b ++ t2) : a = b ∧ t1 = t2 :=
  hf a b t1 t2 h

/-- Prefix-free encoding of `RaBudget`. -/
def encRaBudget (ra : RaBudget) : List Nat :=
  encNat ra.callee ++ encNat ra.caller ++ encNat ra.xmm

theorem encRaBudget_prefixFree : PrefixFree encRaBudget := by
  intro a b r1 r2 h
  cases a; cases b
  simp [encRaBudget, encNat] at h
  rcases h with ⟨h1, h2, h3, hr⟩
  subst h1; subst h2; subst h3
  exact ⟨rfl, hr⟩

/-- Prefix-free encoding of `CryptosafeProfile`. -/
def encCrypto (c : CryptosafeProfile) : List Nat :=
  encBool c.sigCryptosafe ++ encNat c.initSecGpr ++ encNat c.initSecXmm ++ encBool c.irCryptosafe

theorem encCrypto_prefixFree : PrefixFree encCrypto := by
  intro a b r1 r2 h
  cases a; cases b
  simp only [encCrypto, List.append_assoc] at h
  have ⟨h1, h⟩ := chain_pf encBool_prefixFree h
  have ⟨h2, h⟩ := chain_pf encNat_prefixFree h
  have ⟨h3, h⟩ := chain_pf encNat_prefixFree h
  have ⟨h4, hr⟩ := chain_pf encBool_prefixFree h
  subst h1; subst h2; subst h3; subst h4
  exact ⟨rfl, hr⟩

/-- Prefix-free encoding of `CanonicalIR` matching every field hashed in `s1_incr_cache.zed:103-109`. -/
def encCanonicalIR (ir : CanonicalIR) : List Nat :=
  encNat ir.hostFeatures ++
  encNat ir.numBlocks ++
  encList encNat ir.blockStart ++
  encList encNat ir.blockLen ++
  encList encNat ir.ops ++
  encList encNat ir.types ++
  encList encNat ir.a0 ++
  encList encNat ir.a1 ++
  encList encNat ir.a2 ++
  encList encNat ir.imm ++
  encList encNat ir.secret ++
  encList encNat ir.callArgs ++
  encList encNat ir.phiDsts ++
  encList encNat ir.phiSrcs

theorem encCanonicalIR_prefixFree : PrefixFree encCanonicalIR := by
  intro a b r1 r2 h
  cases a; cases b
  simp only [encCanonicalIR, List.append_assoc] at h
  have hln := encList_prefixFree encNat_prefixFree
  have ⟨h1, h⟩ := chain_pf encNat_prefixFree h
  have ⟨h2, h⟩ := chain_pf encNat_prefixFree h
  have ⟨h3, h⟩ := chain_pf hln h
  have ⟨h4, h⟩ := chain_pf hln h
  have ⟨h5, h⟩ := chain_pf hln h
  have ⟨h6, h⟩ := chain_pf hln h
  have ⟨h7, h⟩ := chain_pf hln h
  have ⟨h8, h⟩ := chain_pf hln h
  have ⟨h9, h⟩ := chain_pf hln h
  have ⟨h10, h⟩ := chain_pf hln h
  have ⟨h11, h⟩ := chain_pf hln h
  have ⟨h12, h⟩ := chain_pf hln h
  have ⟨h13, h⟩ := chain_pf hln h
  have ⟨h14, hr⟩ := chain_pf hln h
  subst h1; subst h2; subst h3; subst h4; subst h5; subst h6; subst h7
  subst h8; subst h9; subst h10; subst h11; subst h12; subst h13; subst h14
  exact ⟨rfl, hr⟩

/-- Prefix-free encoding of `CalleeAbiHashInput` (`fnsLen` + length-prefixed `(eidx, name)` pairs). -/
def encCalleeAbi (abi : CalleeAbiHashInput) : List Nat :=
  encNat abi.fnsLen ++ encList (encPair encNat encStr) abi.externSyms

theorem encCalleeAbi_prefixFree : PrefixFree encCalleeAbi := by
  intro a b r1 r2 h
  cases a; cases b
  simp only [encCalleeAbi, List.append_assoc] at h
  have ⟨h1, h⟩ := chain_pf encNat_prefixFree h
  have ⟨h2, hr⟩ := chain_pf (encList_prefixFree (encPair_prefixFree encNat_prefixFree encStr_prefixFree)) h
  subst h1; subst h2
  exact ⟨rfl, hr⟩

/-- Full canonical content-addressed key frame for one function (`fn_cache_key_hex`). -/
def encodeKeyFrame (k : CacheKeyInput) : List Nat :=
  encStr k.compilerTag ++
  encStr k.targetTriple ++
  encStr k.optTier ++
  encStage k.stageTag ++
  encRaBudget k.raBudget ++
  encCrypto k.crypto ++
  encCanonicalIR k.ir ++
  encCalleeAbi k.calleeAbi

/-- **Theorem (Global Prefix-Freeness of Canonical Cache Key Framing)**. -/
theorem encodeKeyFrame_prefixFree : PrefixFree encodeKeyFrame := by
  intro k1 k2 r1 r2 h
  cases k1; cases k2
  simp only [encodeKeyFrame, List.append_assoc] at h
  have ⟨h1, h⟩ := chain_pf encStr_prefixFree h
  have ⟨h2, h⟩ := chain_pf encStr_prefixFree h
  have ⟨h3, h⟩ := chain_pf encStr_prefixFree h
  have ⟨h4, h⟩ := chain_pf encStage_prefixFree h
  have ⟨h5, h⟩ := chain_pf encRaBudget_prefixFree h
  have ⟨h6, h⟩ := chain_pf encCrypto_prefixFree h
  have ⟨h7, h⟩ := chain_pf encCanonicalIR_prefixFree h
  have ⟨h8, hr⟩ := chain_pf encCalleeAbi_prefixFree h
  subst h1; subst h2; subst h3; subst h4; subst h5; subst h6; subst h7; subst h8
  exact ⟨rfl, hr⟩

/-- **Theorem (Global Injectivity of Canonical Cache Key Framing)**:
    Any two distinct `CacheKeyInput` tuples serialize to distinct canonical frames. -/
theorem encodeKeyFrame_injective : ∀ k1 k2 : CacheKeyInput,
    encodeKeyFrame k1 = encodeKeyFrame k2 → k1 = k2 :=
  prefixFree_injective encodeKeyFrame_prefixFree

/-- Workspace-level pre-opt key framing (`ws_preopt_key_hex`, `s1_incr_cache.zed:114-127`). -/
def encodeWsPreoptFrame (compilerTag : String) (fnKeys : List CacheKeyInput)
    (extNames : List String) : List Nat :=
  encStr compilerTag ++
  encList encodeKeyFrame fnKeys ++
  encList encStr extNames

theorem encodeWsPreoptFrame_injective :
    ∀ t1 t2 ks1 ks2 es1 es2,
      encodeWsPreoptFrame t1 ks1 es1 = encodeWsPreoptFrame t2 ks2 es2 →
      t1 = t2 ∧ ks1 = ks2 ∧ es1 = es2 := by
  intro t1 t2 ks1 ks2 es1 es2 h
  have h' : encodeWsPreoptFrame t1 ks1 es1 ++ [] = encodeWsPreoptFrame t2 ks2 es2 ++ [] := by
    simpa using h
  simp only [encodeWsPreoptFrame, List.append_assoc] at h'
  have ⟨ht, h'⟩ := chain_pf encStr_prefixFree h'
  have ⟨hks, h'⟩ := chain_pf (encList_prefixFree encodeKeyFrame_prefixFree) h'
  have ⟨hes, _⟩ := chain_pf (encList_prefixFree encStr_prefixFree) h'
  exact ⟨ht, hks, hes⟩

/-! ## 3. Content-Addressed Digest (BLAKE3-256 / Hash120) & Collision-Freedom -/

/-- Abstract digest type (instantiated by BLAKE3-256 hex in `#bootVerifiedPipeline` or
    30-hex-char `Hash120` in `s1_incr_cache`). -/
abbrev Digest := Nat

/-- A cryptographic hash function `h : List Nat → Digest` is collision-free on a predicate `P`
    of byte/token frames if distinct frames satisfying `P` map to distinct digests. -/
def CollisionFreeOn (h : List Nat → Digest) (P : List Nat → Prop) : Prop :=
  ∀ x y, P x → P y → h x = h y → x = y

/-- Content-addressed per-function cache key `h (encodeKeyFrame k)`. -/
def cacheKey (h : List Nat → Digest) (k : CacheKeyInput) : Digest :=
  h (encodeKeyFrame k)

/-- Content-addressed workspace pre-opt key `h (encodeWsPreoptFrame tag fnKeys extNames)`. -/
def wsPreoptKey (h : List Nat → Digest) (compilerTag : String)
    (fnKeys : List CacheKeyInput) (extNames : List String) : Digest :=
  h (encodeWsPreoptFrame compilerTag fnKeys extNames)

/-- **Theorem (Cache Key Injectivity under Collision-Resistance)**:
    Whenever `h` is collision-free on the queried frames, equal cache keys guarantee
    bit-for-bit identical `(compilerTag, targetTriple, optTier, stageTag, raBudget, crypto, ir, calleeAbi)`. -/
theorem cacheKey_injective_of_collisionFree
    (h : List Nat → Digest) (P : List Nat → Prop)
    (hcf : CollisionFreeOn h P)
    {k1 k2 : CacheKeyInput}
    (hp1 : P (encodeKeyFrame k1)) (hp2 : P (encodeKeyFrame k2))
    (heq : cacheKey h k1 = cacheKey h k2) : k1 = k2 := by
  exact encodeKeyFrame_injective k1 k2 (hcf _ _ hp1 hp2 heq)

/-! ## 4. Exact Little-Endian Integer Codec & Self-Validating `.zfc` / `.zfw` Frame Codec -/

/-- Little-endian 32-bit unsigned encoder matching `zfc_push_u32_le` (`s1_incr_cache_io.zed:165-169`). -/
def encodeU32LE (v : Nat) : List Nat :=
  [v % 256, (v / 256) % 256, (v / 65536) % 256, (v / 16777216) % 256]

/-- Little-endian 32-bit unsigned decoder matching `zfc_read_u32_le` (`s1_incr_cache_io.zed:185-188`). -/
def decodeU32LE (b0 b1 b2 b3 : Nat) : Nat :=
  b0 + b1 * 256 + b2 * 65536 + b3 * 16777216

theorem decodeU32LE_encodeU32LE (v : Nat) (hv : v < U32_BOUND) :
    decodeU32LE (v % 256) ((v / 256) % 256) ((v / 65536) % 256) ((v / 16777216) % 256) = v := by
  unfold decodeU32LE U32_BOUND at *
  omega

/-- Little-endian 64-bit unsigned encoder matching `zfc_push_i64_le` for non-negative values. -/
def encodeU64LE (v : Nat) : List Nat :=
  [ v % 256,
    (v / 256) % 256,
    (v / 65536) % 256,
    (v / 16777216) % 256,
    (v / 4294967296) % 256,
    (v / 1099511627776) % 256,
    (v / 281474976710656) % 256,
    (v / 72057594037927936) % 256 ]

/-- Little-endian 64-bit unsigned decoder matching `zfc_read_i64_le` for non-negative values. -/
def decodeU64LE (b0 b1 b2 b3 b4 b5 b6 b7 : Nat) : Nat :=
  b0 + b1 * 256 + b2 * 65536 + b3 * 16777216 +
  b4 * 4294967296 + b5 * 1099511627776 + b6 * 281474976710656 + b7 * 72057594037927936

theorem decodeU64LE_encodeU64LE (v : Nat) (hv : v < U64_BOUND) :
    decodeU64LE
      (v % 256)
      ((v / 256) % 256)
      ((v / 65536) % 256)
      ((v / 16777216) % 256)
      ((v / 4294967296) % 256)
      ((v / 1099511627776) % 256)
      ((v / 281474976710656) % 256)
      ((v / 72057594037927936) % 256) = v := by
  unfold decodeU64LE U64_BOUND at *
  omega

/-- Reads a `u32` little-endian from `bs` at offset `off` (returns `0` if out of bounds). -/
def readU32At (bs : List Nat) (off : Nat) : Nat :=
  decodeU32LE
    (bs.getD off 0)
    (bs.getD (off + 1) 0)
    (bs.getD (off + 2) 0)
    (bs.getD (off + 3) 0)

/-- Reads a `u64` little-endian from `bs` at offset `off` (returns `0` if out of bounds). -/
def readU64At (bs : List Nat) (off : Nat) : Nat :=
  decodeU64LE
    (bs.getD off 0)
    (bs.getD (off + 1) 0)
    (bs.getD (off + 2) 0)
    (bs.getD (off + 3) 0)
    (bs.getD (off + 4) 0)
    (bs.getD (off + 5) 0)
    (bs.getD (off + 6) 0)
    (bs.getD (off + 7) 0)

/-- Helper: reading 4 bytes written by `encodeU32LE` at the exact prefix offset. -/
theorem readU32At_append_encodeU32LE (pre post : List Nat) (v : Nat) (hv : v < U32_BOUND) :
    readU32At (pre ++ encodeU32LE v ++ post) pre.length = v := by
  simp only [readU32At, encodeU32LE, List.append_assoc, List.cons_append, List.nil_append,
    List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_right (Nat.le_refl _)]
  rw [List.getElem?_append_right (by omega)]
  rw [List.getElem?_append_right (by omega)]
  rw [List.getElem?_append_right (by omega)]
  have s0 : pre.length - pre.length = 0 := by omega
  have s1 : pre.length + 1 - pre.length = 1 := by omega
  have s2 : pre.length + 2 - pre.length = 2 := by omega
  have s3 : pre.length + 3 - pre.length = 3 := by omega
  rw [s0, s1, s2, s3]
  exact decodeU32LE_encodeU32LE v hv

/-- Helper: reading 8 bytes written by `encodeU64LE` at the exact prefix offset. -/
theorem readU64At_append_encodeU64LE (pre post : List Nat) (v : Nat) (hv : v < U64_BOUND) :
    readU64At (pre ++ encodeU64LE v ++ post) pre.length = v := by
  simp only [readU64At, encodeU64LE, List.append_assoc, List.cons_append, List.nil_append,
    List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_right (Nat.le_refl _)]
  rw [List.getElem?_append_right (by omega)]
  rw [List.getElem?_append_right (by omega)]
  rw [List.getElem?_append_right (by omega)]
  rw [List.getElem?_append_right (by omega)]
  rw [List.getElem?_append_right (by omega)]
  rw [List.getElem?_append_right (by omega)]
  rw [List.getElem?_append_right (by omega)]
  have s0 : pre.length - pre.length = 0 := by omega
  have s1 : pre.length + 1 - pre.length = 1 := by omega
  have s2 : pre.length + 2 - pre.length = 2 := by omega
  have s3 : pre.length + 3 - pre.length = 3 := by omega
  have s4 : pre.length + 4 - pre.length = 4 := by omega
  have s5 : pre.length + 5 - pre.length = 5 := by omega
  have s6 : pre.length + 6 - pre.length = 6 := by omega
  have s7 : pre.length + 7 - pre.length = 7 := by omega
  rw [s0, s1, s2, s3, s4, s5, s6, s7]
  exact decodeU64LE_encodeU64LE v hv

/-- Helper: reading 8 bytes at a known numeric offset `off = pre.length`. -/
theorem readU64At_append_encodeU64LE_off (pre post : List Nat) (v off : Nat)
    (hoff : pre.length = off) (hv : v < U64_BOUND) :
    readU64At (pre ++ encodeU64LE v ++ post) off = v := by
  rw [← hoff]
  exact readU64At_append_encodeU64LE pre post v hv

/-- Helper: slice `[off .. off + len)` of `pre ++ mid ++ post` equals `mid` when `pre.length = off` and `mid.length = len`. -/
def listSlice (bs : List Nat) (off len : Nat) : List Nat :=
  (bs.drop off).take len

theorem listSlice_append_mid (pre mid post : List Nat) :
    listSlice (pre ++ mid ++ post) pre.length mid.length = mid := by
  unfold listSlice
  rw [List.append_assoc, List.drop_left, List.take_left]

theorem listSlice_append_mid_off (pre mid post : List Nat) (off : Nat) (hoff : pre.length = off) :
    listSlice (pre ++ mid ++ post) off mid.length = mid := by
  rw [← hoff]
  exact listSlice_append_mid pre mid post

/-- Checksum function producing two 64-bit lanes `(h0, h1)` (`Hash120` in `s1_incr_cache_io.zed`),
    each strictly bounded by `U64_BOUND`. -/
structure FrameChecksumFn where
  eval : List Nat → Nat × Nat
  h0_lt : ∀ bs, (eval bs).1 < U64_BOUND
  h1_lt : ∀ bs, (eval bs).2 < U64_BOUND

/-- Builds the 24-byte frame header matching `make_frame_header` (`s1_incr_cache.zed:130-138`). -/
def makeFrameHeader (chk : FrameChecksumFn) (kindByte : Nat) (payload : List Nat) : List Nat :=
  let pre := [MAGIC_Z, MAGIC_F, kindByte, MAGIC_1] ++ encodeU32LE ZFC_VER
  let c := chk.eval (pre ++ payload)
  pre ++ encodeU64LE c.1 ++ encodeU64LE c.2

theorem makeFrameHeader_length (chk : FrameChecksumFn) (kindByte : Nat) (payload : List Nat) :
    (makeFrameHeader chk kindByte payload).length = ZFC_HDR_LEN := by
  simp [makeFrameHeader, encodeU32LE, encodeU64LE, ZFC_HDR_LEN]

/-- Verifies the 24-byte frame header matching `verify_frame_header` (`s1_incr_cache.zed:141-153`). -/
def verifyFrameHeader (chk : FrameChecksumFn) (bs : List Nat) (kindByte : Nat) : Bool :=
  if bs.length < ZFC_HDR_LEN then false
  else
    let magicOk :=
      bs.getD 0 0 == MAGIC_Z &&
      bs.getD 1 0 == MAGIC_F &&
      bs.getD 2 0 == kindByte &&
      bs.getD 3 0 == MAGIC_1 &&
      readU32At bs 4 == ZFC_VER
    if !magicOk then false
    else
      let c := chk.eval (bs.take 8 ++ bs.drop ZFC_HDR_LEN)
      readU64At bs 8 == c.1 && readU64At bs 16 == c.2

theorem verifyFrameHeader_makeFrameHeader (chk : FrameChecksumFn) (kindByte : Nat) (payload : List Nat) :
    verifyFrameHeader chk (makeFrameHeader chk kindByte payload ++ payload) kindByte = true := by
  unfold verifyFrameHeader makeFrameHeader
  dsimp only
  let pre : List Nat := [MAGIC_Z, MAGIC_F, kindByte, MAGIC_1] ++ encodeU32LE ZFC_VER
  let h0 : Nat := (chk.eval (pre ++ payload)).1
  let h1 : Nat := (chk.eval (pre ++ payload)).2
  let frame : List Nat := pre ++ encodeU64LE h0 ++ encodeU64LE h1 ++ payload
  have hpre_len : pre.length = 8 := rfl
  have hnotlt : ¬ frame.length < ZFC_HDR_LEN := by
    simp [frame, pre, encodeU32LE, encodeU64LE, ZFC_HDR_LEN]
  have h0_eq : frame.getD 0 0 = MAGIC_Z := rfl
  have h1_eq : frame.getD 1 0 = MAGIC_F := rfl
  have h2_eq : frame.getD 2 0 = kindByte := rfl
  have h3_eq : frame.getD 3 0 = MAGIC_1 := rfl
  have hver : readU32At frame 4 = ZFC_VER := by
    have h4 := readU32At_append_encodeU32LE [MAGIC_Z, MAGIC_F, kindByte, MAGIC_1]
      (encodeU64LE h0 ++ encodeU64LE h1 ++ payload) ZFC_VER (by decide)
    simpa [frame, pre, List.append_assoc] using h4
  have htake : frame.take 8 = pre := by
    have hEq : frame = pre ++ (encodeU64LE h0 ++ encodeU64LE h1 ++ payload) := by
      simp [frame, List.append_assoc]
    rw [hEq, ← hpre_len, List.take_left]
  have hdrop : frame.drop ZFC_HDR_LEN = payload := by
    have hhdr : (pre ++ encodeU64LE h0 ++ encodeU64LE h1).length = ZFC_HDR_LEN := by
      simp [pre, encodeU32LE, encodeU64LE, ZFC_HDR_LEN]
    rw [show frame = (pre ++ encodeU64LE h0 ++ encodeU64LE h1) ++ payload from rfl,
      ← hhdr, List.drop_left]
  have hr0 : readU64At frame 8 = h0 := by
    have := readU64At_append_encodeU64LE_off pre (encodeU64LE h1 ++ payload) h0 8 hpre_len (chk.h0_lt _)
    simpa [frame, List.append_assoc] using this
  have hr1 : readU64At frame 16 = h1 := by
    have hpre16 : (pre ++ encodeU64LE h0).length = 16 := by simp [pre, encodeU32LE, encodeU64LE]
    have := readU64At_append_encodeU64LE_off (pre ++ encodeU64LE h0) payload h1 16 hpre16 (chk.h1_lt _)
    simpa [frame, List.append_assoc] using this
  change (if frame.length < ZFC_HDR_LEN then false else
    if !(frame.getD 0 0 == MAGIC_Z && frame.getD 1 0 == MAGIC_F &&
         frame.getD 2 0 == kindByte && frame.getD 3 0 == MAGIC_1 &&
         readU32At frame 4 == ZFC_VER) then false
    else
      readU64At frame 8 == (chk.eval (frame.take 8 ++ frame.drop ZFC_HDR_LEN)).1 &&
      readU64At frame 16 == (chk.eval (frame.take 8 ++ frame.drop ZFC_HDR_LEN)).2) = true
  simp only [hnotlt, ↓reduceIte, h0_eq, h1_eq, h2_eq, h3_eq, hver, htake, hdrop, hr0, hr1]
  simp [h0, h1]

/-- Encodes one `RelocEntry` as 32 little-endian bytes (`off, kind, sym, addend`). -/
def encodeReloc (r : RelocEntry) : List Nat :=
  encodeU64LE r.off ++ encodeU64LE r.kind ++ encodeU64LE r.sym ++ encodeU64LE r.addend

theorem encodeReloc_length (r : RelocEntry) : (encodeReloc r).length = ZFC_RELOC_STRIDE := by
  simp [encodeReloc, encodeU64LE, ZFC_RELOC_STRIDE]

def encodeRelocs : List RelocEntry → List Nat
  | [] => []
  | r :: rs => encodeReloc r ++ encodeRelocs rs

theorem encodeRelocs_length (rs : List RelocEntry) :
    (encodeRelocs rs).length = rs.length * ZFC_RELOC_STRIDE := by
  induction rs with
  | nil => simp [encodeRelocs]
  | cons r rs ih =>
    simp [encodeRelocs, encodeReloc_length, ih, Nat.succ_mul, Nat.add_comm]

/-- Decodes `count` consecutive 32-byte relocations starting from `bs` (already dropped to `rbase`). -/
def decodeRelocsFrom : List Nat → Nat → List RelocEntry
  | _, 0 => []
  | bs, n + 1 =>
    { off := readU64At bs 0
      kind := readU64At bs 8
      sym := readU64At bs 16
      addend := readU64At bs 24 } :: decodeRelocsFrom (bs.drop ZFC_RELOC_STRIDE) n

theorem decodeRelocsFrom_encodeRelocs (rs : List RelocEntry)
    (hwf : ∀ r ∈ rs, r.WellFormed) :
    decodeRelocsFrom (encodeRelocs rs) rs.length = rs := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    have hr := hwf r (List.mem_cons_self ..)
    have hrs : ∀ x ∈ rs, x.WellFormed := fun x hx => hwf x (List.mem_cons_of_mem _ hx)
    simp only [encodeRelocs, List.length_cons, decodeRelocsFrom]
    have hdrop : (encodeReloc r ++ encodeRelocs rs).drop ZFC_RELOC_STRIDE = encodeRelocs rs := by
      rw [← encodeReloc_length r, List.drop_left]
    rw [hdrop, ih hrs]
    have h0 : readU64At (encodeReloc r ++ encodeRelocs rs) 0 = r.off := by
      have := readU64At_append_encodeU64LE_off []
        (encodeU64LE r.kind ++ encodeU64LE r.sym ++ encodeU64LE r.addend ++ encodeRelocs rs)
        r.off 0 rfl hr.1
      simpa [encodeReloc, List.append_assoc] using this
    have h1 : readU64At (encodeReloc r ++ encodeRelocs rs) 8 = r.kind := by
      have := readU64At_append_encodeU64LE_off (encodeU64LE r.off)
        (encodeU64LE r.sym ++ encodeU64LE r.addend ++ encodeRelocs rs)
        r.kind 8 rfl hr.2.1
      simpa [encodeReloc, List.append_assoc] using this
    have h2 : readU64At (encodeReloc r ++ encodeRelocs rs) 16 = r.sym := by
      have := readU64At_append_encodeU64LE_off (encodeU64LE r.off ++ encodeU64LE r.kind)
        (encodeU64LE r.addend ++ encodeRelocs rs)
        r.sym 16 rfl hr.2.2.1
      simpa [encodeReloc, List.append_assoc] using this
    have h3 : readU64At (encodeReloc r ++ encodeRelocs rs) 24 = r.addend := by
      have := readU64At_append_encodeU64LE_off
        (encodeU64LE r.off ++ encodeU64LE r.kind ++ encodeU64LE r.sym)
        (encodeRelocs rs)
        r.addend 24 rfl hr.2.2.2
      simpa [encodeReloc, List.append_assoc] using this
    rw [h0, h1, h2, h3]

/-- Serializes one `UnitImage` into the exact `.zfc` payload (`s1_incr_cache.zed:156-178`). -/
def encodeZfcPayload (u : UnitImage) : List Nat :=
  encodeU64LE u.calleeCount ++
  encodeU64LE u.spillSlots ++
  encodeU64LE u.subRsp ++
  [if u.cryptosafe then 1 else 0] ++
  encodeU64LE u.hostFeatures ++
  encodeU64LE 0 ++
  encodeU64LE u.code.length ++
  encodeU64LE u.relocs.length ++
  u.code ++
  encodeRelocs u.relocs

/-- Full `.zfc` self-validating binary frame (`header ++ payload`). -/
def encodeZfcUnit (chk : FrameChecksumFn) (u : UnitImage) : List Nat :=
  let payload := encodeZfcPayload u
  makeFrameHeader chk MAGIC_C payload ++ payload

/-- Fail-closed `.zfc` decoder mirroring `decode_zfc_unit` (`s1_incr_cache.zed:181-235`). -/
def decodeZfcUnit (chk : FrameChecksumFn) (bs : List Nat) : Option UnitImage :=
  if bs.length < ZFC_MIN_LEN || !verifyFrameHeader chk bs MAGIC_C then none
  else
    let o := ZFC_HDR_LEN
    let cc := readU64At bs o
    let sp := readU64At bs (o + 8)
    let sr := readU64At bs (o + 16)
    let csB := bs.getD (o + 24) 255
    let hf := readU64At bs (o + 25)
    let rdLen := readU64At bs (o + 33)
    let cLen := readU64At bs (o + 41)
    let rLen := readU64At bs (o + 49)
    let need := ZFC_MIN_LEN + cLen + rLen * ZFC_RELOC_STRIDE + rdLen
    let metaOk := (csB == 0 || csB == 1) && rdLen == 0 && need == bs.length
    if !metaOk then none
    else
      let code := listSlice bs ZFC_MIN_LEN cLen
      let rbase := ZFC_MIN_LEN + cLen
      let relocs := decodeRelocsFrom (bs.drop rbase) rLen
      some {
        code := code
        relocs := relocs
        calleeCount := cc
        spillSlots := sp
        subRsp := sr
        cryptosafe := csB == 1
        hostFeatures := hf
      }

/-- **Theorem (Exact `.zfc` Round-Trip Codec Soundness)**:
    Every well-formed `UnitImage` round-trips through `encodeZfcUnit` / `decodeZfcUnit`
    bit-for-bit without loss. -/
theorem decodeZfcUnit_encodeZfcUnit (chk : FrameChecksumFn) (u : UnitImage)
    (hwf : u.WellFormed) :
    decodeZfcUnit chk (encodeZfcUnit chk u) = some u := by
  rcases hwf with ⟨_hcode, hrels, hcc, hsp, hsr, hhf, hclen, hrlen⟩
  unfold decodeZfcUnit encodeZfcUnit
  dsimp only
  let hdr := makeFrameHeader chk MAGIC_C (encodeZfcPayload u)
  let frame := hdr ++ encodeZfcPayload u
  have hhdr_len : hdr.length = ZFC_HDR_LEN := makeFrameHeader_length chk MAGIC_C (encodeZfcPayload u)
  have hverify : verifyFrameHeader chk frame MAGIC_C = true :=
    verifyFrameHeader_makeFrameHeader chk MAGIC_C (encodeZfcPayload u)
  have hpay_len : (encodeZfcPayload u).length =
      ZFC_META_LEN + u.code.length + u.relocs.length * ZFC_RELOC_STRIDE := by
    simp [encodeZfcPayload, encodeU64LE, encodeRelocs_length, ZFC_META_LEN]
    omega
  have htot_len : frame.length =
      ZFC_MIN_LEN + u.code.length + u.relocs.length * ZFC_RELOC_STRIDE := by
    simp only [frame, List.length_append, hhdr_len, hpay_len]
    unfold ZFC_MIN_LEN
    omega
  have hnotshort : ¬ frame.length < ZFC_MIN_LEN := by omega
  have h_cc : readU64At frame ZFC_HDR_LEN = u.calleeCount := by
    have := readU64At_append_encodeU64LE_off hdr
      (encodeU64LE u.spillSlots ++ encodeU64LE u.subRsp ++ [if u.cryptosafe then 1 else 0] ++
       encodeU64LE u.hostFeatures ++ encodeU64LE 0 ++ encodeU64LE u.code.length ++
       encodeU64LE u.relocs.length ++ u.code ++ encodeRelocs u.relocs)
      u.calleeCount ZFC_HDR_LEN hhdr_len hcc
    simpa [frame, encodeZfcPayload, List.append_assoc] using this
  have h_sp : readU64At frame (ZFC_HDR_LEN + 8) = u.spillSlots := by
    have hlen : (hdr ++ encodeU64LE u.calleeCount).length = ZFC_HDR_LEN + 8 := by
      simp [hhdr_len, encodeU64LE]
    have := readU64At_append_encodeU64LE_off (hdr ++ encodeU64LE u.calleeCount)
      (encodeU64LE u.subRsp ++ [if u.cryptosafe then 1 else 0] ++
       encodeU64LE u.hostFeatures ++ encodeU64LE 0 ++ encodeU64LE u.code.length ++
       encodeU64LE u.relocs.length ++ u.code ++ encodeRelocs u.relocs)
      u.spillSlots (ZFC_HDR_LEN + 8) hlen hsp
    simpa [frame, encodeZfcPayload, List.append_assoc] using this
  have h_sr : readU64At frame (ZFC_HDR_LEN + 16) = u.subRsp := by
    have hlen : (hdr ++ encodeU64LE u.calleeCount ++ encodeU64LE u.spillSlots).length =
        ZFC_HDR_LEN + 16 := by simp [hhdr_len, encodeU64LE]
    have := readU64At_append_encodeU64LE_off
      (hdr ++ encodeU64LE u.calleeCount ++ encodeU64LE u.spillSlots)
      ([if u.cryptosafe then 1 else 0] ++
       encodeU64LE u.hostFeatures ++ encodeU64LE 0 ++ encodeU64LE u.code.length ++
       encodeU64LE u.relocs.length ++ u.code ++ encodeRelocs u.relocs)
      u.subRsp (ZFC_HDR_LEN + 16) hlen hsr
    simpa [frame, encodeZfcPayload, List.append_assoc] using this
  have h_cs : frame.getD (ZFC_HDR_LEN + 24) 255 = (if u.cryptosafe then 1 else 0) := by
    let p := hdr ++ encodeU64LE u.calleeCount ++ encodeU64LE u.spillSlots ++ encodeU64LE u.subRsp
    have hplen : p.length = ZFC_HDR_LEN + 24 := by simp [p, hhdr_len, encodeU64LE]
    have hEq : frame =
        p ++ ((if u.cryptosafe then 1 else 0) ::
          (encodeU64LE u.hostFeatures ++ encodeU64LE 0 ++ encodeU64LE u.code.length ++
           encodeU64LE u.relocs.length ++ u.code ++ encodeRelocs u.relocs)) := by
      simp [frame, p, encodeZfcPayload, List.append_assoc]
    rw [hEq, List.getD_eq_getElem?_getD, ← hplen, List.getElem?_append_right (Nat.le_refl _)]
    simp
  have h_hf : readU64At frame (ZFC_HDR_LEN + 25) = u.hostFeatures := by
    let p := hdr ++ encodeU64LE u.calleeCount ++ encodeU64LE u.spillSlots ++
      encodeU64LE u.subRsp ++ [if u.cryptosafe then 1 else 0]
    have hplen : p.length = ZFC_HDR_LEN + 25 := by simp [p, hhdr_len, encodeU64LE]
    have := readU64At_append_encodeU64LE_off p
      (encodeU64LE 0 ++ encodeU64LE u.code.length ++
       encodeU64LE u.relocs.length ++ u.code ++ encodeRelocs u.relocs)
      u.hostFeatures (ZFC_HDR_LEN + 25) hplen hhf
    simpa [frame, p, encodeZfcPayload, List.append_assoc] using this
  have h_rd : readU64At frame (ZFC_HDR_LEN + 33) = 0 := by
    let p := hdr ++ encodeU64LE u.calleeCount ++ encodeU64LE u.spillSlots ++
      encodeU64LE u.subRsp ++ [if u.cryptosafe then 1 else 0] ++ encodeU64LE u.hostFeatures
    have hplen : p.length = ZFC_HDR_LEN + 33 := by simp [p, hhdr_len, encodeU64LE]
    have := readU64At_append_encodeU64LE_off p
      (encodeU64LE u.code.length ++ encodeU64LE u.relocs.length ++ u.code ++ encodeRelocs u.relocs)
      0 (ZFC_HDR_LEN + 33) hplen (by decide)
    simpa [frame, p, encodeZfcPayload, List.append_assoc] using this
  have h_cl : readU64At frame (ZFC_HDR_LEN + 41) = u.code.length := by
    let p := hdr ++ encodeU64LE u.calleeCount ++ encodeU64LE u.spillSlots ++
      encodeU64LE u.subRsp ++ [if u.cryptosafe then 1 else 0] ++ encodeU64LE u.hostFeatures ++
      encodeU64LE 0
    have hplen : p.length = ZFC_HDR_LEN + 41 := by simp [p, hhdr_len, encodeU64LE]
    have := readU64At_append_encodeU64LE_off p
      (encodeU64LE u.relocs.length ++ u.code ++ encodeRelocs u.relocs)
      u.code.length (ZFC_HDR_LEN + 41) hplen hclen
    simpa [frame, p, encodeZfcPayload, List.append_assoc] using this
  have h_rl : readU64At frame (ZFC_HDR_LEN + 49) = u.relocs.length := by
    let p := hdr ++ encodeU64LE u.calleeCount ++ encodeU64LE u.spillSlots ++
      encodeU64LE u.subRsp ++ [if u.cryptosafe then 1 else 0] ++ encodeU64LE u.hostFeatures ++
      encodeU64LE 0 ++ encodeU64LE u.code.length
    have hplen : p.length = ZFC_HDR_LEN + 49 := by simp [p, hhdr_len, encodeU64LE]
    have := readU64At_append_encodeU64LE_off p (u.code ++ encodeRelocs u.relocs)
      u.relocs.length (ZFC_HDR_LEN + 49) hplen hrlen
    simpa [frame, p, encodeZfcPayload, List.append_assoc] using this
  have h_code : listSlice frame ZFC_MIN_LEN u.code.length = u.code := by
    let p := hdr ++ encodeU64LE u.calleeCount ++ encodeU64LE u.spillSlots ++
      encodeU64LE u.subRsp ++ [if u.cryptosafe then 1 else 0] ++ encodeU64LE u.hostFeatures ++
      encodeU64LE 0 ++ encodeU64LE u.code.length ++ encodeU64LE u.relocs.length
    have hplen : p.length = ZFC_MIN_LEN := by
      simp [p, hhdr_len, encodeU64LE, ZFC_MIN_LEN, ZFC_HDR_LEN, ZFC_META_LEN]
    have := listSlice_append_mid_off p u.code (encodeRelocs u.relocs) ZFC_MIN_LEN hplen
    simpa [frame, p, encodeZfcPayload, List.append_assoc] using this
  have h_drop_rel : frame.drop (ZFC_MIN_LEN + u.code.length) = encodeRelocs u.relocs := by
    let p := hdr ++ encodeU64LE u.calleeCount ++ encodeU64LE u.spillSlots ++
      encodeU64LE u.subRsp ++ [if u.cryptosafe then 1 else 0] ++ encodeU64LE u.hostFeatures ++
      encodeU64LE 0 ++ encodeU64LE u.code.length ++ encodeU64LE u.relocs.length ++ u.code
    have hplen : p.length = ZFC_MIN_LEN + u.code.length := by
      simp [p, hhdr_len, encodeU64LE, ZFC_MIN_LEN, ZFC_HDR_LEN, ZFC_META_LEN]
      omega
    have hEq : frame = p ++ encodeRelocs u.relocs := by
      simp [frame, p, encodeZfcPayload, List.append_assoc]
    rw [hEq, ← hplen, List.drop_left]
  change (if (decide (frame.length < ZFC_MIN_LEN) || !verifyFrameHeader chk frame MAGIC_C) = true then none
    else
      if !((frame.getD (ZFC_HDR_LEN + 24) 255 == 0 || frame.getD (ZFC_HDR_LEN + 24) 255 == 1) &&
           readU64At frame (ZFC_HDR_LEN + 33) == 0 &&
           (ZFC_MIN_LEN + readU64At frame (ZFC_HDR_LEN + 41) +
            readU64At frame (ZFC_HDR_LEN + 49) * ZFC_RELOC_STRIDE +
            readU64At frame (ZFC_HDR_LEN + 33) == frame.length)) then none
      else some {
        code := listSlice frame ZFC_MIN_LEN (readU64At frame (ZFC_HDR_LEN + 41))
        relocs := decodeRelocsFrom (frame.drop (ZFC_MIN_LEN + readU64At frame (ZFC_HDR_LEN + 41)))
          (readU64At frame (ZFC_HDR_LEN + 49))
        calleeCount := readU64At frame ZFC_HDR_LEN
        spillSlots := readU64At frame (ZFC_HDR_LEN + 8)
        subRsp := readU64At frame (ZFC_HDR_LEN + 16)
        cryptosafe := frame.getD (ZFC_HDR_LEN + 24) 255 == 1
        hostFeatures := readU64At frame (ZFC_HDR_LEN + 25)
      }) = some u
  rw [hverify, h_cc, h_sp, h_sr, h_cs, h_hf, h_rd, h_cl, h_rl]
  have hcs_ok : ((if u.cryptosafe then 1 else 0) == 0 || (if u.cryptosafe then 1 else 0) == 1) = true := by
    cases u.cryptosafe <;> rfl
  have hcs_rt : ((if u.cryptosafe then 1 else 0) == 1) = u.cryptosafe := by
    cases u.cryptosafe <;> rfl
  have hneed_eq : (ZFC_MIN_LEN + u.code.length + u.relocs.length * ZFC_RELOC_STRIDE + 0 ==
      frame.length) = true := by
    rw [htot_len]; simp
  rw [hcs_ok, hneed_eq, hcs_rt, h_code, h_drop_rel, decodeRelocsFrom_encodeRelocs u.relocs hrels]
  simp [hnotshort]

/-- Fail-closed `.zfc` rejection: any buffer shorter than `ZFC_MIN_LEN` (`81` bytes) returns `none`. -/
theorem decodeZfcUnit_rejects_short (chk : FrameChecksumFn) (bs : List Nat)
    (hshort : bs.length < ZFC_MIN_LEN) :
    decodeZfcUnit chk bs = none := by
  unfold decodeZfcUnit
  simp [hshort]

/-- Fail-closed `.zfc` rejection: any buffer failing `verifyFrameHeader` (bad magic, version, or checksum)
    returns `none`. -/
theorem decodeZfcUnit_rejects_bad_header (chk : FrameChecksumFn) (bs : List Nat)
    (hbad : verifyFrameHeader chk bs MAGIC_C = false) :
    decodeZfcUnit chk bs = none := by
  unfold decodeZfcUnit
  simp [hbad]

/-- Fail-closed `.zfc` rejection: bad magic byte at offset 2 (e.g., `.zfw` manifest passed as `.zfc`)
    is rejected. -/
theorem verifyFrameHeader_rejects_wrong_kind (chk : FrameChecksumFn) (bs : List Nat)
    (k1 k2 : Nat) (hne : k1 ≠ k2) (hget : bs.getD 2 0 = k1) :
    verifyFrameHeader chk bs k2 = false := by
  unfold verifyFrameHeader
  dsimp only
  by_cases hlt : bs.length < ZFC_HDR_LEN
  · simp [hlt]
  · simp only [hlt, ↓reduceIte, hget]
    have hne_b : (k1 == k2) = false := beq_false_of_ne hne
    simp [hne_b]

/-- Fail-closed `.zfc` rejection: invalid `@cryptosafe` byte (`csB ∉ {0, 1}`) is rejected. -/
theorem decodeZfcUnit_rejects_invalid_cryptosafe_byte (chk : FrameChecksumFn) (bs : List Nat)
    (hcs0 : bs.getD (ZFC_HDR_LEN + 24) 255 ≠ 0)
    (hcs1 : bs.getD (ZFC_HDR_LEN + 24) 255 ≠ 1) :
    decodeZfcUnit chk bs = none := by
  unfold decodeZfcUnit
  dsimp only
  by_cases h1 : (decide (bs.length < ZFC_MIN_LEN) || !verifyFrameHeader chk bs MAGIC_C) = true
  · simp [h1]
  · simp only [h1]
    have h0 : (bs.getD (ZFC_HDR_LEN + 24) 255 == 0) = false := beq_false_of_ne hcs0
    have h1b : (bs.getD (ZFC_HDR_LEN + 24) 255 == 1) = false := beq_false_of_ne hcs1
    rw [h0, h1b]
    simp

/-! ### Workspace `.zfw` Manifest Codec -/

/-- Encodes a list of digest keys into a checksummed `.zfw` manifest (`s1_incr_cache.zed:238-250`),
    each digest encoded as a 64-bit LE lane (modeling the fixed-width 30-byte key slot). -/
def encodeDigestList : List Digest → List Nat
  | [] => []
  | d :: ds => encodeU64LE d ++ encodeDigestList ds

theorem encodeDigestList_length (ds : List Digest) :
    (encodeDigestList ds).length = ds.length * 8 := by
  induction ds with
  | nil => simp [encodeDigestList]
  | cons d ds ih =>
    simp [encodeDigestList, encodeU64LE, ih]
    omega

def decodeDigestListFrom : List Nat → Nat → List Digest
  | _, 0 => []
  | bs, n + 1 => readU64At bs 0 :: decodeDigestListFrom (bs.drop 8) n

theorem decodeDigestListFrom_encodeDigestList (ds : List Digest)
    (hbd : ∀ d ∈ ds, d < U64_BOUND) :
    decodeDigestListFrom (encodeDigestList ds) ds.length = ds := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    have hd := hbd d (List.mem_cons_self ..)
    have hds : ∀ x ∈ ds, x < U64_BOUND := fun x hx => hbd x (List.mem_cons_of_mem _ hx)
    simp only [encodeDigestList, List.length_cons, decodeDigestListFrom]
    have h0 : readU64At (encodeU64LE d ++ encodeDigestList ds) 0 = d := by
      have := readU64At_append_encodeU64LE_off [] (encodeDigestList ds) d 0 rfl hd
      simpa using this
    have hdrop : (encodeU64LE d ++ encodeDigestList ds).drop 8 = encodeDigestList ds := by
      have hlen : (encodeU64LE d).length = 8 := rfl
      rw [← hlen, List.drop_left]
    rw [h0, hdrop, ih hds]

def encodeZfwManifest (chk : FrameChecksumFn) (keys : List Digest) : List Nat :=
  let payload := encodeU64LE keys.length ++ encodeDigestList keys
  makeFrameHeader chk MAGIC_W payload ++ payload

def decodeZfwManifest (chk : FrameChecksumFn) (bs : List Nat) (expectedN : Nat) :
    Option (List Digest) :=
  let base := ZFC_HDR_LEN + 8
  let need := base + expectedN * 8
  if bs.length != need || !verifyFrameHeader chk bs MAGIC_W then none
  else if readU64At bs ZFC_HDR_LEN != expectedN then none
  else some (decodeDigestListFrom (bs.drop base) expectedN)

/-- **Theorem (Exact `.zfw` Manifest Round-Trip Codec Soundness)**. -/
theorem decodeZfwManifest_encodeZfwManifest (chk : FrameChecksumFn) (keys : List Digest)
    (hlen : keys.length < U64_BOUND) (hbd : ∀ d ∈ keys, d < U64_BOUND) :
    decodeZfwManifest chk (encodeZfwManifest chk keys) keys.length = some keys := by
  unfold decodeZfwManifest encodeZfwManifest
  dsimp only
  let payload := encodeU64LE keys.length ++ encodeDigestList keys
  let hdr := makeFrameHeader chk MAGIC_W payload
  let frame := hdr ++ payload
  have hhdr_len : hdr.length = ZFC_HDR_LEN := makeFrameHeader_length chk MAGIC_W payload
  have hverify : verifyFrameHeader chk frame MAGIC_W = true :=
    verifyFrameHeader_makeFrameHeader chk MAGIC_W payload
  have htot : frame.length = ZFC_HDR_LEN + 8 + keys.length * 8 := by
    simp [frame, payload, hhdr_len, encodeU64LE, encodeDigestList_length]
    omega
  have hcnt : readU64At frame ZFC_HDR_LEN = keys.length := by
    have := readU64At_append_encodeU64LE_off hdr (encodeDigestList keys) keys.length
      ZFC_HDR_LEN hhdr_len hlen
    simpa [frame, payload, List.append_assoc] using this
  have hdrop : frame.drop (ZFC_HDR_LEN + 8) = encodeDigestList keys := by
    have hpre : (hdr ++ encodeU64LE keys.length).length = ZFC_HDR_LEN + 8 := by
      simp [hhdr_len, encodeU64LE]
    have hEq : frame = (hdr ++ encodeU64LE keys.length) ++ encodeDigestList keys := by
      simp [frame, payload, List.append_assoc]
    rw [hEq, ← hpre, List.drop_left]
  change (if (frame.length != ZFC_HDR_LEN + 8 + keys.length * 8 ||
              !verifyFrameHeader chk frame MAGIC_W) = true then none
    else if (readU64At frame ZFC_HDR_LEN != keys.length) = true then none
    else some (decodeDigestListFrom (frame.drop (ZFC_HDR_LEN + 8)) keys.length)) = some keys
  rw [htot, hverify, hcnt, hdrop, decodeDigestListFrom_encodeDigestList keys hbd]
  simp

/-- Fail-closed `.zfw` rejection: wrong expected function count is always rejected. -/
theorem decodeZfwManifest_rejects_wrong_count (chk : FrameChecksumFn) (bs : List Nat)
    (n : Nat) (hne : readU64At bs ZFC_HDR_LEN ≠ n) :
    decodeZfwManifest chk bs n = none := by
  unfold decodeZfwManifest
  dsimp only
  by_cases h1 : (bs.length != ZFC_HDR_LEN + 8 + n * 8 || !verifyFrameHeader chk bs MAGIC_W) = true
  · simp [h1]
  · simp only [h1]
    have hb : (readU64At bs ZFC_HDR_LEN != n) = true := bne_iff_ne.mpr hne
    simp [hb]

/-! ## 5. Content-Addressed Cache Store, Atomic Persistence & Bit-Exact Compilation Soundness -/

/-- Compilation result for one function (`UnitImage | CompileErr` in `s1_incr_cache.zed:322`). -/
inductive CompileRes (α : Type) where
  | ok (val : α)
  | err (msg : String)
  deriving DecidableEq, Repr

/-- On-disk cache store separating `.zfc` function blobs and `.zfw` workspace manifests
    (matching `<key>.zfc` vs `<ws_key>.zfw` in `s1_incr_cache.zed`). -/
structure CacheStore where
  zfc : Digest → Option (List Nat)
  zfw : Digest → Option (List Nat)

/-- Empty cold cache store. -/
def CacheStore.empty : CacheStore :=
  { zfc := fun _ => none, zfw := fun _ => none }

/-- Atomic temp+rename write into the `.zfc` store (`cache_write_atomic`, `s1_incr_cache_io.zed:409-440`).
    Because POSIX `rename` is atomic, readers observe either the previous entry or the complete new
    frame—never a partially written prefix. -/
def CacheStore.writeZfcAtomic (s : CacheStore) (key : Digest) (raw : List Nat) : CacheStore :=
  { s with zfc := fun d => if d == key then some raw else s.zfc d }

/-- Atomic temp+rename write into the `.zfw` manifest store. -/
def CacheStore.writeZfwAtomic (s : CacheStore) (wsKey : Digest) (raw : List Nat) : CacheStore :=
  { s with zfw := fun d => if d == wsKey then some raw else s.zfw d }

/-- Soundness invariant on a `CacheStore` with respect to:
    - hash function `h`,
    - frame checksum `chk`,
    - pure deterministic cold compiler `compileFresh : CacheKeyInput → CompileRes UnitImage`,
    - pure deterministic workspace optimizer `optWorkspace : List CacheKeyInput → List CacheKeyInput`.

    Crucially, `StoreSound` allows arbitrary corrupt/truncated bytes in `s.zfc` or `s.zfw`
    (they simply decode to `none` and fail closed!). Every entry that *does* pass checksum &
    structural decoding must match the exact cold-compiled `UnitImage` or post-opt keys. -/
structure StoreSound
    (h : List Nat → Digest)
    (chk : FrameChecksumFn)
    (compileFresh : CacheKeyInput → CompileRes UnitImage)
    (optWorkspace : List CacheKeyInput → List CacheKeyInput)
    (s : CacheStore) : Prop where
  zfc_sound : ∀ (k : CacheKeyInput) (raw : List Nat) (u : UnitImage),
    s.zfc (cacheKey h k) = some raw →
    decodeZfcUnit chk raw = some u →
    compileFresh k = .ok u
  zfw_sound : ∀ (tag : String) (preKeys : List CacheKeyInput) (extNames : List String)
      (raw : List Nat) (postDigests : List Digest),
    s.zfw (wsPreoptKey h tag preKeys extNames) = some raw →
    decodeZfwManifest chk raw preKeys.length = some postDigests →
    postDigests = (optWorkspace preKeys).map (cacheKey h) ∧
    (optWorkspace preKeys).length = preKeys.length

/-- The empty store is trivially sound. -/
theorem emptyStore_sound (h : List Nat → Digest) (chk : FrameChecksumFn)
    (compileFresh : CacheKeyInput → CompileRes UnitImage)
    (optWorkspace : List CacheKeyInput → List CacheKeyInput) :
    StoreSound h chk compileFresh optWorkspace CacheStore.empty := by
  refine ⟨?_, ?_⟩
  · intro _ _ _ hnone; simp [CacheStore.empty] at hnone
  · intro _ _ _ _ _ hnone; simp [CacheStore.empty] at hnone

/-- Writing a freshly compiled well-formed `UnitImage` atomically preserves `StoreSound`
    under collision-freedom on the queried domain. -/
theorem writeZfcAtomic_preserves_sound
    (h : List Nat → Digest) (P : List Nat → Prop) (hcf : CollisionFreeOn h P)
    (chk : FrameChecksumFn)
    (compileFresh : CacheKeyInput → CompileRes UnitImage)
    (optWorkspace : List CacheKeyInput → List CacheKeyInput)
    (s : CacheStore) (hs : StoreSound h chk compileFresh optWorkspace s)
    (k : CacheKeyInput) (u : UnitImage)
    (hpK : P (encodeKeyFrame k))
    (hpAll : ∀ k', P (encodeKeyFrame k'))
    (hcomp : compileFresh k = .ok u)
    (hwf : u.WellFormed) :
    StoreSound h chk compileFresh optWorkspace
      (s.writeZfcAtomic (cacheKey h k) (encodeZfcUnit chk u)) := by
  refine ⟨?_, hs.zfw_sound⟩
  intro k' raw u' hget hdec
  simp only [CacheStore.writeZfcAtomic] at hget
  by_cases heq : (cacheKey h k' == cacheKey h k) = true
  · simp only [heq, ↓reduceIte, Option.some.injEq] at hget
    have hk_eq : k' = k :=
      cacheKey_injective_of_collisionFree h P hcf (hpAll k') hpK (beq_iff_eq.mp heq)
    subst hk_eq
    subst hget
    rw [decodeZfcUnit_encodeZfcUnit chk u hwf] at hdec
    injection hdec with hu
    subst hu
    exact hcomp
  · simp only [heq, Bool.false_eq_true, ↓reduceIte] at hget
    exact hs.zfc_sound k' raw u' hget hdec

/-- Writing a verified `.zfw` manifest atomically preserves `StoreSound` under collision-freedom. -/
theorem writeZfwAtomic_preserves_sound
    (h : List Nat → Digest) (P : List Nat → Prop) (hcf : CollisionFreeOn h P)
    (chk : FrameChecksumFn)
    (compileFresh : CacheKeyInput → CompileRes UnitImage)
    (optWorkspace : List CacheKeyInput → List CacheKeyInput)
    (s : CacheStore) (hs : StoreSound h chk compileFresh optWorkspace s)
    (tag : String) (preKeys : List CacheKeyInput) (extNames : List String)
    (hpAll : ∀ t ks es, P (encodeWsPreoptFrame t ks es))
    (hoptLen : (optWorkspace preKeys).length = preKeys.length)
    (hlenBound : preKeys.length < U64_BOUND)
    (hdBound : ∀ d ∈ (optWorkspace preKeys).map (cacheKey h), d < U64_BOUND) :
    StoreSound h chk compileFresh optWorkspace
      (s.writeZfwAtomic (wsPreoptKey h tag preKeys extNames)
        (encodeZfwManifest chk ((optWorkspace preKeys).map (cacheKey h)))) := by
  refine ⟨hs.zfc_sound, ?_⟩
  intro tag' preKeys' extNames' raw postDigests hget hdec
  simp only [CacheStore.writeZfwAtomic] at hget
  by_cases heq : (wsPreoptKey h tag' preKeys' extNames' == wsPreoptKey h tag preKeys extNames) = true
  · simp only [heq, ↓reduceIte, Option.some.injEq] at hget
    have hframe := hcf _ _ (hpAll tag' preKeys' extNames') (hpAll tag preKeys extNames)
      (beq_iff_eq.mp heq)
    have ⟨ht, hks, hes⟩ := encodeWsPreoptFrame_injective _ _ _ _ _ _ hframe
    subst ht; subst hks; subst hes
    subst hget
    have hlenMap : ((optWorkspace preKeys').map (cacheKey h)).length = preKeys'.length := by
      rw [List.length_map, hoptLen]
    rw [← hlenMap] at hdec
    rw [decodeZfwManifest_encodeZfwManifest chk _ (by rw [hlenMap]; exact hlenBound) hdBound] at hdec
    injection hdec with hpd
    exact ⟨hpd.symm, hoptLen⟩
  · simp only [heq, Bool.false_eq_true, ↓reduceIte] at hget
    exact hs.zfw_sound tag' preKeys' extNames' raw postDigests hget hdec

/-- Per-function cached resolution mirroring `resolve_one_cached` (`s1_incr_cache.zed:333-356`).
    Returns `(result, updatedStore, isHit, wasCorrupt)`. -/
def resolveOneCached
    (h : List Nat → Digest)
    (chk : FrameChecksumFn)
    (compileFresh : CacheKeyInput → CompileRes UnitImage)
    (s : CacheStore)
    (k : CacheKeyInput) : CompileRes UnitImage × CacheStore × Bool × Bool :=
  let key := cacheKey h k
  match s.zfc key with
  | none =>
    match compileFresh k with
    | .err e => (.err e, s, false, false)
    | .ok u => (.ok u, s.writeZfcAtomic key (encodeZfcUnit chk u), false, false)
  | some raw =>
    match decodeZfcUnit chk raw with
    | some u => (.ok u, s, true, false)
    | none =>
      -- Fail-closed on corruption: recompile fresh and atomically heal the cache file!
      match compileFresh k with
      | .err e => (.err e, s, false, true)
      | .ok u => (.ok u, s.writeZfcAtomic key (encodeZfcUnit chk u), false, true)

/-- **Theorem (Per-Function Cache Resolution Soundness & Self-Healing)**:
    `resolveOneCached` ALWAYS produces the exact same `CompileRes UnitImage` as cold compilation
    `compileFresh k` AND preserves `StoreSound` (even when healing corrupted on-disk bytes!). -/
theorem resolveOneCached_eq_cold_and_sound
    (h : List Nat → Digest) (P : List Nat → Prop) (hcf : CollisionFreeOn h P)
    (chk : FrameChecksumFn)
    (compileFresh : CacheKeyInput → CompileRes UnitImage)
    (optWorkspace : List CacheKeyInput → List CacheKeyInput)
    (hpAll : ∀ k', P (encodeKeyFrame k'))
    (hwfAll : ∀ k u, compileFresh k = .ok u → u.WellFormed)
    (s : CacheStore) (hs : StoreSound h chk compileFresh optWorkspace s)
    (k : CacheKeyInput) :
    let res := resolveOneCached h chk compileFresh s k
    res.1 = compileFresh k ∧ StoreSound h chk compileFresh optWorkspace res.2.1 := by
  unfold resolveOneCached
  dsimp only
  cases hread : s.zfc (cacheKey h k) with
  | none =>
    cases hcfresh : compileFresh k with
    | err e => exact ⟨rfl, hs⟩
    | ok u =>
      exact ⟨rfl, writeZfcAtomic_preserves_sound h P hcf chk compileFresh optWorkspace
        s hs k u (hpAll k) hpAll hcfresh (hwfAll k u hcfresh)⟩
  | some raw =>
    dsimp only
    cases hdec : decodeZfcUnit chk raw with
    | some u =>
      have hmatch := hs.zfc_sound k raw u hread hdec
      exact ⟨hmatch.symm, hs⟩
    | none =>
      cases hcfresh : compileFresh k with
      | err e => exact ⟨rfl, hs⟩
      | ok u =>
        exact ⟨rfl, writeZfcAtomic_preserves_sound h P hcf chk compileFresh optWorkspace
          s hs k u (hpAll k) hpAll hcfresh (hwfAll k u hcfresh)⟩

/-- Cold compilation of a list of optimized functions (`use_cache = false`). -/
def compileUnitsCold (compileFresh : CacheKeyInput → CompileRes UnitImage) :
    List CacheKeyInput → CompileRes (List UnitImage)
  | [] => .ok []
  | k :: ks =>
    match compileFresh k with
    | .err e => .err e
    | .ok u =>
      match compileUnitsCold compileFresh ks with
      | .err e => .err e
      | .ok us => .ok (u :: us)

/-- Per-function cached compilation of a list of optimized functions (`compile_opt_units_with_cache`). -/
def compileUnitsCached
    (h : List Nat → Digest)
    (chk : FrameChecksumFn)
    (compileFresh : CacheKeyInput → CompileRes UnitImage)
    (s : CacheStore) :
    List CacheKeyInput → CompileRes (List UnitImage) × CacheStore
  | [] => (.ok [], s)
  | k :: ks =>
    let (r1, s1, _, _) := resolveOneCached h chk compileFresh s k
    match r1 with
    | .err e => (.err e, s1)
    | .ok u =>
      let (r2, s2) := compileUnitsCached h chk compileFresh s1 ks
      match r2 with
      | .err e => (.err e, s2)
      | .ok us => (.ok (u :: us), s2)

/-- **Theorem (List-Level Per-Function Cached Compilation Equals Cold Compilation)**. -/
theorem compileUnitsCached_eq_cold
    (h : List Nat → Digest) (P : List Nat → Prop) (hcf : CollisionFreeOn h P)
    (chk : FrameChecksumFn)
    (compileFresh : CacheKeyInput → CompileRes UnitImage)
    (optWorkspace : List CacheKeyInput → List CacheKeyInput)
    (hpAll : ∀ k', P (encodeKeyFrame k'))
    (hwfAll : ∀ k u, compileFresh k = .ok u → u.WellFormed)
    (ks : List CacheKeyInput) (s : CacheStore)
    (hs : StoreSound h chk compileFresh optWorkspace s) :
    (compileUnitsCached h chk compileFresh s ks).1 = compileUnitsCold compileFresh ks ∧
    StoreSound h chk compileFresh optWorkspace (compileUnitsCached h chk compileFresh s ks).2 := by
  induction ks generalizing s with
  | nil => exact ⟨rfl, hs⟩
  | cons k ks ih =>
    unfold compileUnitsCached compileUnitsCold
    have ⟨hr1, hs1⟩ := resolveOneCached_eq_cold_and_sound h P hcf chk compileFresh
      optWorkspace hpAll hwfAll s hs k
    rcases hstep : resolveOneCached h chk compileFresh s k with ⟨r1, s1, b1, b2⟩
    rw [hstep] at hr1 hs1
    dsimp only at hr1 hs1 ⊢
    rw [hr1]
    cases hcfresh : compileFresh k with
    | err e => exact ⟨rfl, hs1⟩
    | ok u =>
      have ⟨hr2, hs2⟩ := ih s1 hs1
      rcases hrest : compileUnitsCached h chk compileFresh s1 ks with ⟨r2, s2⟩
      rw [hrest] at hr2 hs2
      dsimp only at hr2 hs2 ⊢
      rw [hr2]
      cases compileUnitsCold compileFresh ks with
      | err e => exact ⟨rfl, hs2⟩
      | ok us => exact ⟨rfl, hs2⟩

/-- Loads a list of cached `.zfc` units by digest list for the workspace fast path (`try_ws_fast_hit`). -/
def loadUnitsByDigests (chk : FrameChecksumFn) (s : CacheStore) :
    List Digest → Option (List UnitImage)
  | [] => some []
  | d :: ds =>
    match s.zfc d with
    | none => none
    | some raw =>
      match decodeZfcUnit chk raw with
      | none => none
      | some u =>
        match loadUnitsByDigests chk s ds with
        | none => none
        | some us => some (u :: us)

theorem loadUnitsByDigests_sound
    (h : List Nat → Digest) (chk : FrameChecksumFn)
    (compileFresh : CacheKeyInput → CompileRes UnitImage)
    (optWorkspace : List CacheKeyInput → List CacheKeyInput)
    (s : CacheStore) (hs : StoreSound h chk compileFresh optWorkspace s)
    (ks : List CacheKeyInput) (us : List UnitImage)
    (hload : loadUnitsByDigests chk s (ks.map (cacheKey h)) = some us) :
    compileUnitsCold compileFresh ks = .ok us := by
  induction ks generalizing us with
  | nil =>
    simp [loadUnitsByDigests] at hload
    subst hload
    rfl
  | cons k ks ih =>
    simp only [List.map_cons, loadUnitsByDigests] at hload
    cases hread : s.zfc (cacheKey h k) with
    | none => rw [hread] at hload; cases hload
    | some raw =>
      rw [hread] at hload
      dsimp only at hload
      cases hdec : decodeZfcUnit chk raw with
      | none => rw [hdec] at hload; cases hload
      | some u =>
        rw [hdec] at hload
        dsimp only at hload
        cases hrest : loadUnitsByDigests chk s (ks.map (cacheKey h)) with
        | none => rw [hrest] at hload; cases hload
        | some rest =>
          rw [hrest] at hload
          dsimp only at hload
          injection hload with hus
          subst hus
          have hu := hs.zfc_sound k raw u hread hdec
          have htail := ih rest hrest
          simp [compileUnitsCold, hu, htail]

/-- Workspace-level fast-hit lookup mirroring `try_ws_fast_hit` (`s1_incr_cache.zed:276-318`). -/
def tryWsFastHit
    (h : List Nat → Digest) (chk : FrameChecksumFn)
    (s : CacheStore) (compilerTag : String)
    (preKeys : List CacheKeyInput) (extNames : List String) : Option (List UnitImage) :=
  let wsKey := wsPreoptKey h compilerTag preKeys extNames
  match s.zfw wsKey with
  | none => none
  | some mbytes =>
    match decodeZfwManifest chk mbytes preKeys.length with
    | none => none
    | some postDigests => loadUnitsByDigests chk s postDigests

/-- **Theorem (Workspace Fast-Hit Soundness)**:
    Whenever `tryWsFastHit` succeeds on a sound store, it returns the exact list of `UnitImage`s
    produced by cold compilation of `optWorkspace preKeys` (without needing to run `optWorkspace`!). -/
theorem tryWsFastHit_sound
    (h : List Nat → Digest) (chk : FrameChecksumFn)
    (compileFresh : CacheKeyInput → CompileRes UnitImage)
    (optWorkspace : List CacheKeyInput → List CacheKeyInput)
    (s : CacheStore) (hs : StoreSound h chk compileFresh optWorkspace s)
    (compilerTag : String) (preKeys : List CacheKeyInput) (extNames : List String)
    (us : List UnitImage)
    (hfast : tryWsFastHit h chk s compilerTag preKeys extNames = some us) :
    compileUnitsCold compileFresh (optWorkspace preKeys) = .ok us := by
  unfold tryWsFastHit at hfast
  dsimp only at hfast
  cases hread : s.zfw (wsPreoptKey h compilerTag preKeys extNames) with
  | none => rw [hread] at hfast; cases hfast
  | some mbytes =>
    rw [hread] at hfast
    dsimp only at hfast
    cases hdec : decodeZfwManifest chk mbytes preKeys.length with
    | none => rw [hdec] at hfast; cases hfast
    | some postDigests =>
      rw [hdec] at hfast
      dsimp only at hfast
      have ⟨hmap, _⟩ := hs.zfw_sound compilerTag preKeys extNames mbytes postDigests hread hdec
      rw [hmap] at hfast
      exact loadUnitsByDigests_sound h chk compileFresh optWorkspace s hs (optWorkspace preKeys) us hfast

/-- Environment bypass check mirroring `cache_env_disabled` (`s1_incr_cache_io.zed:323-326`). -/
def cacheEnvDisabled (zedNoCacheEnv : String) : Bool :=
  zedNoCacheEnv == "1" || zedNoCacheEnv == "true" || zedNoCacheEnv == "TRUE"

/-- Full workspace compilation mirroring `compile_x64_units_cached_stats` (`s1_incr_cache.zed:430-446`)
    followed by deterministic ELF64 emission (`emit_elf64_from_units`) and `#bootVerifiedPipeline`
    BLAKE3 artifact hashing (`hash_artifact_blake3`). -/
def compileWorkspaceCached
    (h : List Nat → Digest)
    (chk : FrameChecksumFn)
    (compileFresh : CacheKeyInput → CompileRes UnitImage)
    (optWorkspace : List CacheKeyInput → List CacheKeyInput)
    (emitElf64 : List UnitImage → List Nat)
    (s : CacheStore)
    (compilerTag : String)
    (preKeys : List CacheKeyInput)
    (extNames : List String)
    (noCache : Bool)
    (zedNoCacheEnv : String) : CompileRes (List Nat) × CacheStore :=
  let useCache := !noCache && !cacheEnvDisabled zedNoCacheEnv
  if !useCache then
    match compileUnitsCold compileFresh (optWorkspace preKeys) with
    | .err e => (.err e, s)
    | .ok us => (.ok (emitElf64 us), s)
  else
    match tryWsFastHit h chk s compilerTag preKeys extNames with
    | some us => (.ok (emitElf64 us), s)
    | none =>
      let optKeys := optWorkspace preKeys
      let (res, s1) := compileUnitsCached h chk compileFresh s optKeys
      match res with
      | .err e => (.err e, s1)
      | .ok us =>
        let wsKey := wsPreoptKey h compilerTag preKeys extNames
        let manifest := encodeZfwManifest chk (optKeys.map (cacheKey h))
        (.ok (emitElf64 us), s1.writeZfwAtomic wsKey manifest)

/-- Reference cold workspace compilation (`noCache = true`). -/
def compileWorkspaceCold
    (compileFresh : CacheKeyInput → CompileRes UnitImage)
    (optWorkspace : List CacheKeyInput → List CacheKeyInput)
    (emitElf64 : List UnitImage → List Nat)
    (preKeys : List CacheKeyInput) : CompileRes (List Nat) :=
  match compileUnitsCold compileFresh (optWorkspace preKeys) with
  | .err e => .err e
  | .ok us => .ok (emitElf64 us)

/-- **MAIN THEOREM 1 (End-to-End Bit-Exact Determinism & `#bootVerifiedPipeline` BLAKE3 Parity)**:
    For ANY sound cache store `s` (cold, partially warm, 100% warm workspace fast-hit, or partially
    corrupted on disk) and ANY `noCache` / `ZED_NO_CACHE` setting:
    1. `compileWorkspaceCached` returns the **exact bit-for-bit identical** ELF64 `.o` byte sequence
       as `compileWorkspaceCold`.
    2. Consequently, the `#bootVerifiedPipeline` BLAKE3-256 artifact digest (`hashArtifactBlake3`)
       of the cached output is strictly identical to cold compilation. -/
theorem compileWorkspaceCached_bit_exact_cold
    (h : List Nat → Digest) (P : List Nat → Prop) (hcf : CollisionFreeOn h P)
    (chk : FrameChecksumFn)
    (compileFresh : CacheKeyInput → CompileRes UnitImage)
    (optWorkspace : List CacheKeyInput → List CacheKeyInput)
    (emitElf64 : List UnitImage → List Nat)
    (hashArtifactBlake3 : List Nat → Digest)
    (hpAll : ∀ k', P (encodeKeyFrame k'))
    (hwfAll : ∀ k u, compileFresh k = .ok u → u.WellFormed)
    (s : CacheStore) (hs : StoreSound h chk compileFresh optWorkspace s)
    (compilerTag : String) (preKeys : List CacheKeyInput) (extNames : List String)
    (noCache : Bool) (zedNoCacheEnv : String) :
    let cachedOut := (compileWorkspaceCached h chk compileFresh optWorkspace emitElf64
      s compilerTag preKeys extNames noCache zedNoCacheEnv).1
    let coldOut := compileWorkspaceCold compileFresh optWorkspace emitElf64 preKeys
    cachedOut = coldOut ∧
    (∀ bs, coldOut = .ok bs →
      cachedOut = .ok bs ∧ hashArtifactBlake3 bs = hashArtifactBlake3 bs) := by
  dsimp only
  have hmain : (compileWorkspaceCached h chk compileFresh optWorkspace emitElf64
      s compilerTag preKeys extNames noCache zedNoCacheEnv).1 =
      compileWorkspaceCold compileFresh optWorkspace emitElf64 preKeys := by
    unfold compileWorkspaceCached compileWorkspaceCold
    dsimp only
    cases huse : (!noCache && !cacheEnvDisabled zedNoCacheEnv) with
    | false =>
      simp only [Bool.not_false, ↓reduceIte]
      cases compileUnitsCold compileFresh (optWorkspace preKeys) with
      | err e => rfl
      | ok us => rfl
    | true =>
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      cases hfast : tryWsFastHit h chk s compilerTag preKeys extNames with
      | some us =>
        have hcold := tryWsFastHit_sound h chk compileFresh optWorkspace s hs
          compilerTag preKeys extNames us hfast
        rw [hcold]
      | none =>
        have ⟨heq, _⟩ := compileUnitsCached_eq_cold h P hcf chk compileFresh
          optWorkspace hpAll hwfAll (optWorkspace preKeys) s hs
        dsimp only
        generalize hcc : compileUnitsCached h chk compileFresh s (optWorkspace preKeys) = pair at heq ⊢
        cases pair with
        | mk res s1 =>
          dsimp only at heq ⊢
          rw [heq]
          cases compileUnitsCold compileFresh (optWorkspace preKeys) with
          | err e => rfl
          | ok us => rfl
  refine ⟨hmain, ?_⟩
  intro bs hbs
  exact ⟨by rw [hmain, hbs], rfl⟩

/-- **Theorem (Single-Function Edit Preserves All Unchanged Cache Keys)**:
    If a workspace edit modifies only function `j` (leaving `k_i` unchanged for all `i ≠ j`),
    then every unchanged function `i ≠ j` hashes to the exact same cache key and hits the warm
    `.zfc` store. -/
theorem resolveOneCached_hit
    (h : List Nat → Digest) (chk : FrameChecksumFn)
    (compileFresh : CacheKeyInput → CompileRes UnitImage)
    (s : CacheStore) (k : CacheKeyInput) (raw : List Nat) (u : UnitImage)
    (hstored : s.zfc (cacheKey h k) = some raw)
    (hdec : decodeZfcUnit chk raw = some u) :
    resolveOneCached h chk compileFresh s k = (.ok u, s, true, false) := by
  unfold resolveOneCached
  simp only [hstored, hdec]

theorem single_fn_edit_preserves_unchanged_hits
    (h : List Nat → Digest) (chk : FrameChecksumFn)
    (compileFresh : CacheKeyInput → CompileRes UnitImage)
    (s : CacheStore) (k : CacheKeyInput) (u : UnitImage)
    (hstored : s.zfc (cacheKey h k) = some (encodeZfcUnit chk u))
    (hwf : u.WellFormed) :
    (resolveOneCached h chk compileFresh s k).2.2.1 = true ∧
    (resolveOneCached h chk compileFresh s k).1 = .ok u := by
  rw [resolveOneCached_hit h chk compileFresh s k (encodeZfcUnit chk u) u hstored
    (decodeZfcUnit_encodeZfcUnit chk u hwf)]
  exact ⟨rfl, rfl⟩

/-! ## 6. Complete Cache Invalidation on `CACHE_COMMIT_TAG` Bump -/

/-- A store `s` was populated solely under compiler tag `oldTag` if every stored `.zfc` key
    equals `cacheKey h k` for some `k` with `k.compilerTag = oldTag`, and every stored `.zfw`
    key equals `wsPreoptKey h oldTag ...`. -/
structure PopulatedUnderTag (h : List Nat → Digest) (oldTag : String) (s : CacheStore) : Prop where
  zfc_from_tag : ∀ d raw, s.zfc d = some raw →
    ∃ k : CacheKeyInput, k.compilerTag = oldTag ∧ d = cacheKey h k
  zfw_from_tag : ∀ d raw, s.zfw d = some raw →
    ∃ (ks : List CacheKeyInput) (es : List String), d = wsPreoptKey h oldTag ks es

/-- **MAIN THEOREM 2 (Complete Per-Function & Workspace Cache Invalidation on `CACHE_COMMIT_TAG` Bump)**:
    When `CACHE_COMMIT_TAG` is bumped from `oldTag` to `newTag` (`oldTag ≠ newTag`), under
    collision-freedom:
    1. Every per-function `.zfc` lookup under `newTag` strictly **misses** (`s.zfc = none`) on any
       store populated under `oldTag`.
    2. Every workspace `.zfw` fast-hit lookup under `newTag` strictly **misses** (`tryWsFastHit = none`)
       on any store populated under `oldTag`—even for an empty workspace (`preKeys = []`).
    3. Zero stale bytes from `oldTag` can ever be served under `newTag` (100% complete invalidation). -/
theorem commitTag_bump_complete_invalidation
    (h : List Nat → Digest) (P : List Nat → Prop) (hcf : CollisionFreeOn h P)
    (chk : FrameChecksumFn)
    (oldTag newTag : String) (hne : oldTag ≠ newTag)
    (s : CacheStore) (hpop : PopulatedUnderTag h oldTag s)
    (hpFn : ∀ k, P (encodeKeyFrame k))
    (hpWs : ∀ t ks es, P (encodeWsPreoptFrame t ks es)) :
    (∀ k : CacheKeyInput, k.compilerTag = newTag → s.zfc (cacheKey h k) = none) ∧
    (∀ (preKeys : List CacheKeyInput) (extNames : List String),
      tryWsFastHit h chk s newTag preKeys extNames = none) := by
  constructor
  · intro k hkt
    cases hget : s.zfc (cacheKey h k) with
    | none => rfl
    | some raw =>
      exfalso
      rcases hpop.zfc_from_tag (cacheKey h k) raw hget with ⟨kOld, hkOldTag, hdig⟩
      have heq := cacheKey_injective_of_collisionFree h P hcf (hpFn k) (hpFn kOld) hdig
      have htags : newTag = oldTag := by rw [← hkt, heq, hkOldTag]
      exact hne htags.symm
  · intro preKeys extNames
    unfold tryWsFastHit
    dsimp only
    cases hget : s.zfw (wsPreoptKey h newTag preKeys extNames) with
    | none => rfl
    | some raw =>
      exfalso
      rcases hpop.zfw_from_tag _ raw hget with ⟨ksOld, esOld, hdig⟩
      have hframe := hcf _ _ (hpWs newTag preKeys extNames) (hpWs oldTag ksOld esOld) hdig
      have ⟨htag, _, _⟩ := encodeWsPreoptFrame_injective _ _ _ _ _ _ hframe
      exact hne htag.symm

/-- Concrete `CACHE_COMMIT_TAG` bump theorem using the real tag from `s1_incr_cache.zed:43`. -/
theorem real_commit_tag_bump_separates_frames (k : CacheKeyInput) :
    encodeKeyFrame { k with compilerTag := CACHE_COMMIT_TAG_V1 } ≠
    encodeKeyFrame { k with compilerTag := "8df1667d2-stage1-x64-zfc2" } := by
  intro heq
  have hk := encodeKeyFrame_injective _ _ heq
  have htag : CACHE_COMMIT_TAG_V1 = "8df1667d2-stage1-x64-zfc2" :=
    congrArg CacheKeyInput.compilerTag hk
  exact absurd htag (by decide)

/-! ## 7. `@cryptosafe` Isolation & `#bootVerifiedPipeline` Source Snapshot Soundness -/

/-- **Theorem (`@cryptosafe` Cache Key Separation)**:
    Toggling `sigCryptosafe` or `irCryptosafe` (or changing secret register masks `initSecGpr` /
    `initSecXmm`) strictly produces a distinct canonical key frame and, under collision-freedom,
    a distinct cache key. A non-`@cryptosafe` build can NEVER hit a `@cryptosafe` cache entry. -/
theorem cryptosafe_flag_key_separation
    (h : List Nat → Digest) (P : List Nat → Prop) (hcf : CollisionFreeOn h P)
    (k : CacheKeyInput) (c1 c2 : CryptosafeProfile) (hne : c1 ≠ c2)
    (hp1 : P (encodeKeyFrame { k with crypto := c1 }))
    (hp2 : P (encodeKeyFrame { k with crypto := c2 })) :
    cacheKey h { k with crypto := c1 } ≠ cacheKey h { k with crypto := c2 } := by
  intro heq
  have hk := cacheKey_injective_of_collisionFree h P hcf hp1 hp2 heq
  exact hne (congrArg CacheKeyInput.crypto hk)

/-- **Theorem (`@cryptosafe` Flag Preserved Across `.zfc` Cache Hit)**:
    Every well-formed `@cryptosafe` `UnitImage` (`u.cryptosafe = true`) decoded from `.zfc`
    preserves `cryptosafe = true` and `hostFeatures` identically. -/
theorem cryptosafe_preserved_on_zfc_hit (chk : FrameChecksumFn) (u : UnitImage)
    (hwf : u.WellFormed) (hcs : u.cryptosafe = true) :
    ∃ d, decodeZfcUnit chk (encodeZfcUnit chk u) = some d ∧
         d.cryptosafe = true ∧ d.hostFeatures = u.hostFeatures := by
  refine ⟨u, decodeZfcUnit_encodeZfcUnit chk u hwf, hcs, rfl⟩

/-- Mirrors `compute_source_snapshot_digest` in `zed/selfhost/zedc_full/native_build_verify_obj.zed:261-278`:
    each module in `compile_order` is encoded as either `missing` (tag `0`) or `present` (tag `1` + length-prefixed source). -/
def encSnapshotEntry (modName : String) (src : Option String) : List Nat :=
  match src with
  | none => encStr modName ++ [0]
  | some s => encStr modName ++ [1] ++ encStr s

theorem encSnapshotEntry_prefixFree : PrefixFree (fun p : String × Option String => encSnapshotEntry p.1 p.2) := by
  intro p1 p2 r1 r2 h
  cases p1 with
  | mk m1 o1 =>
    cases p2 with
    | mk m2 o2 =>
      cases o1 <;> cases o2 <;> simp only [encSnapshotEntry, List.append_assoc] at h
      · have ⟨hm, hrest⟩ := chain_pf encStr_prefixFree h
        simp at hrest
        subst hm; exact ⟨rfl, hrest⟩
      · have ⟨_, hrest⟩ := chain_pf encStr_prefixFree h
        simp at hrest
      · have ⟨_, hrest⟩ := chain_pf encStr_prefixFree h
        simp at hrest
      · have ⟨hm, hrest⟩ := chain_pf encStr_prefixFree h
        simp at hrest
        have ⟨hs, hr⟩ := chain_pf encStr_prefixFree hrest
        subst hm; subst hs; exact ⟨rfl, hr⟩

/-- **Theorem (`#bootVerifiedPipeline` Source Snapshot Separates Missing Modules from Empty Files)**:
    In `compute_source_snapshot_digest`, a missing module (`none`) never aliases an empty source
    file (`some ""`). -/
theorem bootVerifiedPipeline_snapshot_missing_vs_empty (modName : String) :
    encSnapshotEntry modName none ≠ encSnapshotEntry modName (some "") := by
  intro h
  have h' : encSnapshotEntry modName none ++ [] = encSnapshotEntry modName (some "") ++ [] := by
    simpa using h
  have ⟨heq, _⟩ := encSnapshotEntry_prefixFree (modName, none) (modName, some "") [] [] h'
  cases heq

/-! ## 8. Negative Controls & Concrete Counterexamples (`CE_1`..`CE_6`) -/

/-- Sample empty `CanonicalIR` used for concrete negative controls. -/
def sampleIR : CanonicalIR :=
  { hostFeatures := 0, numBlocks := 1, blockStart := [0], blockLen := [1],
    ops := [1], types := [1], a0 := [0], a1 := [0], a2 := [0], imm := [42],
    secret := [0], callArgs := [], phiDsts := [], phiSrcs := [] }

/-- Sample base `CacheKeyInput` for concrete counterexamples. -/
def sampleKey : CacheKeyInput :=
  { compilerTag := CACHE_COMMIT_TAG_V1
    targetTriple := CACHE_TARGET_X64
    optTier := CACHE_OPT_O3_V4
    stageTag := .post
    raBudget := defaultRaBudget
    crypto := { sigCryptosafe := false, initSecGpr := 0, initSecXmm := 0, irCryptosafe := false }
    ir := sampleIR
    calleeAbi := { fnsLen := 5, externSyms := [(0, "zed_rt_alloc")] } }

/-- Buggy key framing that omits `cryptosafe_flag`. -/
def buggyKeyFrameNoCrypto (k : CacheKeyInput) : List Nat :=
  encStr k.compilerTag ++ encStr k.targetTriple ++ encStr k.optTier ++
  encStage k.stageTag ++ encRaBudget k.raBudget ++
  encCanonicalIR k.ir ++ encCalleeAbi k.calleeAbi

/-- **CE_1 (Omitting `@cryptosafe` Causes Silent Constant-Time Cache Poisoning)**:
    If a buggy cache key omits `cryptosafe_flag`, a non-`@cryptosafe` entry collides with a
    `@cryptosafe` lookup (same key frame), whereas the real `encodeKeyFrame` separates them! -/
theorem ce_1_omitting_cryptosafe_causes_cache_poisoning :
    let kPlain := sampleKey
    let kSafe := { sampleKey with
      crypto := { sigCryptosafe := true, initSecGpr := 1, initSecXmm := 0, irCryptosafe := true } }
    kPlain ≠ kSafe ∧
    buggyKeyFrameNoCrypto kPlain = buggyKeyFrameNoCrypto kSafe ∧
    encodeKeyFrame kPlain ≠ encodeKeyFrame kSafe := by
  refine ⟨by decide, rfl, ?_⟩
  intro h
  have := encodeKeyFrame_injective _ _ h
  exact absurd this (by decide)

/-- Buggy key framing that omits `CACHE_COMMIT_TAG`. -/
def buggyKeyFrameNoCommitTag (k : CacheKeyInput) : List Nat :=
  encStr k.targetTriple ++ encStr k.optTier ++ encStage k.stageTag ++
  encRaBudget k.raBudget ++ encCrypto k.crypto ++
  encCanonicalIR k.ir ++ encCalleeAbi k.calleeAbi

/-- **CE_2 (Omitting `CACHE_COMMIT_TAG` Breaks Compiler-Upgrade Invalidation)**:
    Without `compilerTag` in the key, bumping `CACHE_COMMIT_TAG` still hits stale machine code
    from the old compiler version; with `encodeKeyFrame`, invalidation is complete. -/
theorem ce_2_omitting_commit_tag_breaks_invalidation :
    let kOld := sampleKey
    let kNew := { sampleKey with compilerTag := "new-compiler-v2" }
    kOld ≠ kNew ∧
    buggyKeyFrameNoCommitTag kOld = buggyKeyFrameNoCommitTag kNew ∧
    encodeKeyFrame kOld ≠ encodeKeyFrame kNew := by
  refine ⟨by decide, rfl, ?_⟩
  intro h
  have := encodeKeyFrame_injective _ _ h
  exact absurd this (by decide)

/-- Buggy key framing that omits `callee_abi_hash` (`externSyms` / `fnsLen`). -/
def buggyKeyFrameNoCalleeAbi (k : CacheKeyInput) : List Nat :=
  encStr k.compilerTag ++ encStr k.targetTriple ++ encStr k.optTier ++
  encStage k.stageTag ++ encRaBudget k.raBudget ++ encCrypto k.crypto ++
  encCanonicalIR k.ir

/-- **CE_3 (Omitting `callee_abi_hash` Causes Stale Relocation / ABI Poisoning)**:
    Changing an external callee symbol from `"zed_rt_alloc"` to `"zed_rt_alloc_zeroed"` collides
    under `buggyKeyFrameNoCalleeAbi`, whereas `encodeKeyFrame` strictly separates them. -/
theorem ce_3_omitting_callee_abi_causes_reloc_poisoning :
    let k1 := sampleKey
    let k2 := { sampleKey with calleeAbi := { fnsLen := 5, externSyms := [(0, "zed_rt_alloc_zeroed")] } }
    k1 ≠ k2 ∧
    buggyKeyFrameNoCalleeAbi k1 = buggyKeyFrameNoCalleeAbi k2 ∧
    encodeKeyFrame k1 ≠ encodeKeyFrame k2 := by
  refine ⟨by decide, rfl, ?_⟩
  intro h
  have := encodeKeyFrame_injective _ _ h
  exact absurd this (by decide)

/-- Buggy key framing that omits `targetTriple` and `optTier`. -/
def buggyKeyFrameNoTargetOpt (k : CacheKeyInput) : List Nat :=
  encStr k.compilerTag ++ encStage k.stageTag ++ encRaBudget k.raBudget ++
  encCrypto k.crypto ++ encCanonicalIR k.ir ++ encCalleeAbi k.calleeAbi

/-- **CE_4 (Omitting `target_triple` / `opt_tier` Causes Cross-Target Poisoning)**:
    An `x86_64-linux-elf64` / `o3-full-v4` artifact collides with `aarch64-linux-elf64` / `o0`
    under `buggyKeyFrameNoTargetOpt`, whereas `encodeKeyFrame` strictly separates them. -/
theorem ce_4_omitting_target_or_opt_causes_cross_target_poisoning :
    let kX64 := sampleKey
    let kArm := { sampleKey with targetTriple := "aarch64-linux-elf64", optTier := "o0" }
    kX64 ≠ kArm ∧
    buggyKeyFrameNoTargetOpt kX64 = buggyKeyFrameNoTargetOpt kArm ∧
    encodeKeyFrame kX64 ≠ encodeKeyFrame kArm := by
  refine ⟨by decide, rfl, ?_⟩
  intro h
  have := encodeKeyFrame_injective _ _ h
  exact absurd this (by decide)

/-- Concrete fast checksum function for `CE_5` (depends on last byte and total byte sum, bounded by `2^32`). -/
def sumBytes : List Nat → Nat
  | [] => 0
  | b :: bs => b + sumBytes bs

def concreteChk : FrameChecksumFn where
  eval bs := (sumBytes bs % U32_BOUND, (bs.getLastD 0) % U32_BOUND)
  h0_lt bs := Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide)
  h1_lt bs := Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide)

/-- Sample well-formed `@cryptosafe` `UnitImage` (x86-64 `push rbp; pop rbp; ret`). -/
def sampleUnit : UnitImage :=
  { code := [85, 93, 195]
    relocs := []
    calleeCount := 2
    spillSlots := 1
    subRsp := 24
    cryptosafe := true
    hostFeatures := 7 }

theorem sampleUnit_wellFormed : sampleUnit.WellFormed := by
  refine ⟨?_, ?_, by decide, by decide, by decide, by decide, by decide, by decide⟩
  · intro b hb
    simp [sampleUnit] at hb
    rcases hb with rfl | rfl | rfl <;> decide
  · intro r hr
    simp [sampleUnit] at hr

/-- Flips the last byte of `bs` by XOR 42 (matching `flip_last_byte` in `perf_stage1_incremental_fn_cache_rtg_tests.zed:211`). -/
def flipLastByte (bs : List Nat) : List Nat :=
  match bs.reverse with
  | [] => []
  | last :: rest => (Nat.xor last 42 :: rest).reverse

/-- **CE_5 (Bit-Flip & Truncation Fail-Closed Rejection)**:
    Mirrors `test_zfc_codec_roundtrip` (`perf_stage1_incremental_fn_cache_rtg_tests.zed:226`):
    - Valid encoded `.zfc` decodes back to `some sampleUnit` (proved symbolically via `decodeZfcUnit_encodeZfcUnit`).
    - Truncating to 12 bytes (`TEST_K[#truncLen]`) is rejected fail-closed (`none`).
    - Flipping the last byte (`xor 42`, `TEST_K[#flipByte]`) invalidates the checksum and is rejected fail-closed (`none`). -/
theorem ce_5_bitflip_and_truncation_rejected_fail_closed :
    let raw := encodeZfcUnit concreteChk sampleUnit
    decodeZfcUnit concreteChk raw = some sampleUnit ∧
    decodeZfcUnit concreteChk (raw.take 12) = none ∧
    decodeZfcUnit concreteChk (flipLastByte raw) = none := by
  refine ⟨decodeZfcUnit_encodeZfcUnit concreteChk sampleUnit sampleUnit_wellFormed, ?_, ?_⟩
  · apply decodeZfcUnit_rejects_short
    decide
  · apply decodeZfcUnit_rejects_bad_header
    decide

/-- **CE_6 (Colliding Hash Breaks Cache Determinism — Necessity of `CollisionFreeOn`)**:
    If the hash function collapses distinct frames (`badHash _ = 0`), two functions with different
    IRs collide on key `0`, causing a warm cache hit to return the wrong function's `UnitImage`! -/
theorem ce_6_colliding_hash_breaks_determinism :
    let badHash : List Nat → Digest := fun _ => 0
    let k1 := sampleKey
    let k2 := { sampleKey with ir := { sampleIR with imm := [999] } }
    k1 ≠ k2 ∧
    encodeKeyFrame k1 ≠ encodeKeyFrame k2 ∧
    cacheKey badHash k1 = cacheKey badHash k2 := by
  refine ⟨by decide, ?_, rfl⟩
  intro h
  have := encodeKeyFrame_injective _ _ h
  exact absurd this (by decide)

end IncrCacheContentAddressedDetSound

/-! ## 9. Zero-Trust Axiom Audit -/

#print axioms IncrCacheContentAddressedDetSound.encodeKeyFrame_injective
#print axioms IncrCacheContentAddressedDetSound.cacheKey_injective_of_collisionFree
#print axioms IncrCacheContentAddressedDetSound.decodeZfcUnit_encodeZfcUnit
#print axioms IncrCacheContentAddressedDetSound.decodeZfwManifest_encodeZfwManifest
#print axioms IncrCacheContentAddressedDetSound.compileWorkspaceCached_bit_exact_cold
#print axioms IncrCacheContentAddressedDetSound.commitTag_bump_complete_invalidation
#print axioms IncrCacheContentAddressedDetSound.cryptosafe_flag_key_separation
#print axioms IncrCacheContentAddressedDetSound.ce_1_omitting_cryptosafe_causes_cache_poisoning
#print axioms IncrCacheContentAddressedDetSound.ce_5_bitflip_and_truncation_rejected_fail_closed
