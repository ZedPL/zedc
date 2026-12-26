/-!
# Soundness of Content-Addressed Incremental Function IR Caching (`s1_incr_cache`)
Standalone Lean 4 (`Init` only) formalization proving that injective
content-addressed cache keys over `(ast_hash, callee_sig_hash, opt_flags)`
guarantee cache-hit IR equals freshly lowered IR, with fail-closed corruption
recovery, key sensitivity to AST / callee-signature / optimization-flag edits,
warm-cache idempotency, eviction safety, and workspace batch equivalence.
-/

namespace Zed.S1IncrCacheSound

/-! ## 1. Core Domain Types & Canonical Key Framing -/
/-- Optimization and target compilation flags affecting function IR lowering. -/
structure OptFlags where
  optLevel : Nat
  cryptosafe : Bool
  hostFeatures : Nat
  raCallee : Nat
  raCaller : Nat
  raXmm : Nat
  deriving DecidableEq, Repr
/-- Complete semantic input to deterministic per-function IR lowering. -/
structure FnLowerInput (Ast CalleeSig : Type) where
  ast : Ast
  calleeSigs : List CalleeSig
  optFlags : OptFlags
  deriving DecidableEq, Repr
/-- Structured content-addressed cache key over `(ast_hash, callee_sig_hash, opt_flags)`. -/
structure CacheKey where
  astHash : Nat
  calleeSigHash : Nat
  optFlags : OptFlags
  deriving DecidableEq, Repr
abbrev KeyDigest := List Nat
def encodeOptFlags (f : OptFlags) : List Nat :=
  [f.optLevel, if f.cryptosafe then 1 else 0, f.hostFeatures, f.raCallee, f.raCaller, f.raXmm]
def encodeCacheKey (k : CacheKey) : KeyDigest :=
  1 :: k.astHash :: k.calleeSigHash :: encodeOptFlags k.optFlags
def frameWords (ws : List Nat) : List Nat := ws.length :: ws
def framePair (xs ys : List Nat) : List Nat := frameWords xs ++ frameWords ys
def Injective {α β : Type} (f : α → β) : Prop := ∀ x y, f x = f y → x = y

/-! ## 2. Injectivity of Canonical Key Encoding & Key Derivation -/
theorem bool_toNat_injective {a b : Bool}
    (h : (if a then (1 : Nat) else 0) = (if b then 1 else 0)) : a = b := by cases a <;> cases b <;> simp at h <;> rfl
theorem encodeOptFlags_injective {f₁ f₂ : OptFlags}
    (h : encodeOptFlags f₁ = encodeOptFlags f₂) : f₁ = f₂ := by
  cases f₁; cases f₂
  simp only [encodeOptFlags, List.cons.injEq, and_true] at h
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  have h2' := bool_toNat_injective h2
  subst h1; subst h2'; subst h3; subst h4; subst h5; subst h6; rfl
theorem encodeCacheKey_injective {k₁ k₂ : CacheKey}
    (h : encodeCacheKey k₁ = encodeCacheKey k₂) : k₁ = k₂ := by
  cases k₁; cases k₂
  simp only [encodeCacheKey, List.cons.injEq] at h
  obtain ⟨_, hAst, hSig, hOpt⟩ := h
  have hOpt' := encodeOptFlags_injective hOpt
  subst hAst; subst hSig; subst hOpt'; rfl
private theorem list_append_eq_of_length_eq {α : Type} :
    ∀ {xs₁ xs₂ ys₁ ys₂ : List α},
      xs₁.length = xs₂.length → xs₁ ++ ys₁ = xs₂ ++ ys₂ → xs₁ = xs₂ ∧ ys₁ = ys₂
  | [], [], _, _, _, h => ⟨rfl, h⟩
  | _ :: _, [], _, _, hlen, _ => by simp at hlen
  | [], _ :: _, _, _, hlen, _ => by simp at hlen
  | x₁ :: xs₁, x₂ :: xs₂, ys₁, ys₂, hlen, h => by
      simp only [List.cons_append, List.cons.injEq] at h
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      obtain ⟨hx, hrest⟩ := h
      obtain ⟨hxs, hys⟩ := list_append_eq_of_length_eq hlen hrest
      exact ⟨by rw [hx, hxs], hys⟩
/-- Length-prefixed framing prevents cross-field boundary collisions. -/
theorem framePair_injective {xs₁ xs₂ ys₁ ys₂ : List Nat}
    (h : framePair xs₁ ys₁ = framePair xs₂ ys₂) : xs₁ = xs₂ ∧ ys₁ = ys₂ := by
  unfold framePair frameWords at h
  simp only [List.cons_append, List.cons.injEq] at h
  obtain ⟨hlen, hrest⟩ := h
  obtain ⟨hxs, hys⟩ := list_append_eq_of_length_eq hlen hrest
  simp only [List.cons.injEq] at hys
  exact ⟨hxs, hys.2⟩
def deriveCacheKey {Ast CalleeSig : Type}
    (astHash : Ast → Nat) (calleeSigHash : List CalleeSig → Nat)
    (inp : FnLowerInput Ast CalleeSig) : CacheKey :=
  { astHash := astHash inp.ast, calleeSigHash := calleeSigHash inp.calleeSigs, optFlags := inp.optFlags }
def keyOf {Ast CalleeSig : Type}
    (astHash : Ast → Nat) (calleeSigHash : List CalleeSig → Nat)
    (inp : FnLowerInput Ast CalleeSig) : KeyDigest :=
  encodeCacheKey (deriveCacheKey astHash calleeSigHash inp)

section KeyInjectivity
variable {Ast CalleeSig : Type} {astHash : Ast → Nat} {calleeSigHash : List CalleeSig → Nat}
theorem deriveCacheKey_injective (hAst : Injective astHash) (hSig : Injective calleeSigHash) :
    Injective (deriveCacheKey astHash calleeSigHash) := by
  intro i₁ i₂ hEq; cases i₁; cases i₂
  simp only [deriveCacheKey, CacheKey.mk.injEq] at hEq
  obtain ⟨h1, h2, h3⟩ := hEq
  have ha := hAst _ _ h1; have hs := hSig _ _ h2
  subst ha; subst hs; subst h3; rfl
/-- Main key injectivity theorem: injective component hashes yield an injective key. -/
theorem keyOf_injective (hAst : Injective astHash) (hSig : Injective calleeSigHash) :
    Injective (keyOf astHash calleeSigHash) := fun i₁ i₂ hEq =>
  deriveCacheKey_injective hAst hSig i₁ i₂ (encodeCacheKey_injective hEq)

/-! ## 3. Cache Invalidation Sensitivity Theorems -/
theorem key_changes_on_ast_edit (hAst : Injective astHash) (hSig : Injective calleeSigHash)
    {i₁ i₂ : FnLowerInput Ast CalleeSig} (hDiff : i₁.ast ≠ i₂.ast) :
    keyOf astHash calleeSigHash i₁ ≠ keyOf astHash calleeSigHash i₂ := fun hEq =>
  hDiff (congrArg FnLowerInput.ast (keyOf_injective hAst hSig i₁ i₂ hEq))
theorem key_changes_on_callee_sig_edit (hAst : Injective astHash) (hSig : Injective calleeSigHash)
    {i₁ i₂ : FnLowerInput Ast CalleeSig} (hDiff : i₁.calleeSigs ≠ i₂.calleeSigs) :
    keyOf astHash calleeSigHash i₁ ≠ keyOf astHash calleeSigHash i₂ := fun hEq =>
  hDiff (congrArg FnLowerInput.calleeSigs (keyOf_injective hAst hSig i₁ i₂ hEq))
theorem key_changes_on_opt_flags_edit (hAst : Injective astHash) (hSig : Injective calleeSigHash)
    {i₁ i₂ : FnLowerInput Ast CalleeSig} (hDiff : i₁.optFlags ≠ i₂.optFlags) :
    keyOf astHash calleeSigHash i₁ ≠ keyOf astHash calleeSigHash i₂ := fun hEq =>
  hDiff (congrArg FnLowerInput.optFlags (keyOf_injective hAst hSig i₁ i₂ hEq))

end KeyInjectivity

/-! ## 4. Fail-Closed Entry Framing & Content-Addressed Cache Store -/
/-- Checksum-protected cached artifact (models `.zfc` frame on disk). -/
structure CacheEntry (IrFunc : Type) where
  magic : Nat
  version : Nat
  payload : IrFunc
  storedChecksum : Nat
  deriving DecidableEq, Repr
def zfcMagic : Nat := 67
def zfcVersion : Nat := 1
def encodeEntry {IrFunc : Type} (checksum : IrFunc → Nat) (ir : IrFunc) : CacheEntry IrFunc :=
  { magic := zfcMagic, version := zfcVersion, payload := ir, storedChecksum := checksum ir }
def decodeEntry {IrFunc : Type} (checksum : IrFunc → Nat) (e : CacheEntry IrFunc) : Option IrFunc :=
  if e.magic = zfcMagic ∧ e.version = zfcVersion ∧ e.storedChecksum = checksum e.payload then
    some e.payload
  else none
theorem decode_encode_roundtrip {IrFunc : Type} (checksum : IrFunc → Nat) (ir : IrFunc) :
    decodeEntry checksum (encodeEntry checksum ir) = some ir := by simp [decodeEntry, encodeEntry]
abbrev IncrCache (IrFunc : Type) := List (KeyDigest × CacheEntry IrFunc)
def emptyCache {IrFunc : Type} : IncrCache IrFunc := []
def cacheLookup {IrFunc : Type} : IncrCache IrFunc → KeyDigest → Option (CacheEntry IrFunc)
  | [], _ => none
  | (k', e) :: rest, k => if k' = k then some e else cacheLookup rest k
def cachePut {IrFunc : Type} (c : IncrCache IrFunc) (k : KeyDigest) (e : CacheEntry IrFunc) :
    IncrCache IrFunc := (k, e) :: c
def cacheEvict {IrFunc : Type} (keep : KeyDigest → Bool) (c : IncrCache IrFunc) : IncrCache IrFunc :=
  c.filter (fun kv => keep kv.1)
theorem cacheLookup_put_same {IrFunc : Type} (c : IncrCache IrFunc) (k : KeyDigest)
    (e : CacheEntry IrFunc) : cacheLookup (cachePut c k e) k = some e := by simp [cachePut, cacheLookup]
theorem cacheLookup_put_other {IrFunc : Type} (c : IncrCache IrFunc) {k₁ k₂ : KeyDigest}
    (hNe : k₁ ≠ k₂) (e : CacheEntry IrFunc) :
    cacheLookup (cachePut c k₁ e) k₂ = cacheLookup c k₂ := by simp [cachePut, cacheLookup, hNe]

/-! ## 5. Cache Soundness Invariant & Incremental Compilation Semantics -/
/--
Soundness invariant: every decodable entry stored under key `k` equals `lower inp`
for every `FnLowerInput` whose derived key is `k`.
-/
def CacheSound {Ast CalleeSig IrFunc : Type}
    (lower : FnLowerInput Ast CalleeSig → IrFunc)
    (keyFn : FnLowerInput Ast CalleeSig → KeyDigest)
    (checksum : IrFunc → Nat) (c : IncrCache IrFunc) : Prop :=
  ∀ k e ir, cacheLookup c k = some e → decodeEntry checksum e = some ir →
    ∀ inp, keyFn inp = k → ir = lower inp
inductive CacheEvent where
  | hit | miss | corruptRecompiled | bypassed
  deriving DecidableEq, Repr
structure CompileStepOut (IrFunc : Type) where
  ir : IrFunc
  cache : IncrCache IrFunc
  event : CacheEvent
  deriving Repr
def compileWithCache {Ast CalleeSig IrFunc : Type}
    (lower : FnLowerInput Ast CalleeSig → IrFunc)
    (keyFn : FnLowerInput Ast CalleeSig → KeyDigest) (checksum : IrFunc → Nat)
    (noCache : Bool) (c : IncrCache IrFunc) (inp : FnLowerInput Ast CalleeSig) :
    CompileStepOut IrFunc :=
  if noCache then { ir := lower inp, cache := c, event := CacheEvent.bypassed }
  else
    let k := keyFn inp
    match cacheLookup c k with
    | none =>
        let ir := lower inp
        { ir := ir, cache := cachePut c k (encodeEntry checksum ir), event := CacheEvent.miss }
    | some e =>
        match decodeEntry checksum e with
        | some ir => { ir := ir, cache := c, event := CacheEvent.hit }
        | none =>
            let ir := lower inp
            { ir := ir, cache := cachePut c k (encodeEntry checksum ir),
              event := CacheEvent.corruptRecompiled }

/-! ## 6. Core Soundness, Equivalence, Self-Healing & Warm-Cache Theorems -/

section CacheSoundness
variable {Ast CalleeSig IrFunc : Type}
variable {lower : FnLowerInput Ast CalleeSig → IrFunc}
variable {keyFn : FnLowerInput Ast CalleeSig → KeyDigest}
variable {checksum : IrFunc → Nat}
theorem emptyCache_sound (lower : FnLowerInput Ast CalleeSig → IrFunc)
    (keyFn : FnLowerInput Ast CalleeSig → KeyDigest) (checksum : IrFunc → Nat) :
    CacheSound lower keyFn checksum (emptyCache : IncrCache IrFunc) := fun _ _ _ h => by simp [emptyCache, cacheLookup] at h
theorem cachePut_preserves_sound (hInj : Injective keyFn)
    {c : IncrCache IrFunc} (hSound : CacheSound lower keyFn checksum c)
    (inp₀ : FnLowerInput Ast CalleeSig) :
    CacheSound lower keyFn checksum
      (cachePut c (keyFn inp₀) (encodeEntry checksum (lower inp₀))) := by
  intro k e ir hLook hDec inp hKey
  by_cases hEq : keyFn inp₀ = k
  · subst hEq
    rw [cacheLookup_put_same] at hLook; cases hLook
    rw [decode_encode_roundtrip] at hDec; cases hDec
    rw [hInj inp inp₀ hKey]
  · rw [cacheLookup_put_other c hEq] at hLook
    exact hSound k e ir hLook hDec inp hKey
/-- **Core Cache-Hit Soundness**: under `CacheSound`, any cache hit equals freshly lowered IR. -/
theorem cacheHit_eq_freshLower
    {astHash : Ast → Nat} {calleeSigHash : List CalleeSig → Nat} {c : IncrCache IrFunc}
    (hSound : CacheSound lower (keyOf astHash calleeSigHash) checksum c)
    {noCache : Bool} {inp : FnLowerInput Ast CalleeSig}
    (hHit : (compileWithCache lower (keyOf astHash calleeSigHash) checksum noCache c inp).event
              = CacheEvent.hit) :
    (compileWithCache lower (keyOf astHash calleeSigHash) checksum noCache c inp).ir
      = lower inp := by
  unfold compileWithCache at hHit ⊢
  cases noCache
  · simp only [Bool.false_eq_true, ↓reduceIte] at hHit ⊢
    cases hLook : cacheLookup c (keyOf astHash calleeSigHash inp) with
    | none => simp [hLook] at hHit
    | some e =>
        simp only [hLook] at hHit ⊢
        cases hDec : decodeEntry checksum e with
        | none => simp [hDec] at hHit
        | some ir =>
            simp only
            exact hSound (keyOf astHash calleeSigHash inp) e ir hLook hDec inp rfl
  · simp at hHit
/-- **Total Output Equivalence**: across all four paths, output IR equals `lower inp`. -/
theorem compileWithCache_ir_eq_fresh
    {c : IncrCache IrFunc} (hSound : CacheSound lower keyFn checksum c)
    (noCache : Bool) (inp : FnLowerInput Ast CalleeSig) :
    (compileWithCache lower keyFn checksum noCache c inp).ir = lower inp := by
  unfold compileWithCache
  cases noCache
  · simp only [Bool.false_eq_true, ↓reduceIte]
    cases hLook : cacheLookup c (keyFn inp) with
    | none => rfl
    | some e =>
        simp only
        cases hDec : decodeEntry checksum e with
        | none => rfl
        | some ir => exact hSound (keyFn inp) e ir hLook hDec inp rfl
  · rfl
/-- **Inductive Preservation**: injective hashes guarantee `compileWithCache` preserves `CacheSound`. -/
theorem compileWithCache_preserves_sound
    {astHash : Ast → Nat} {calleeSigHash : List CalleeSig → Nat}
    (hAst : Injective astHash) (hSig : Injective calleeSigHash) {c : IncrCache IrFunc}
    (hSound : CacheSound lower (keyOf astHash calleeSigHash) checksum c)
    (noCache : Bool) (inp : FnLowerInput Ast CalleeSig) :
    CacheSound lower (keyOf astHash calleeSigHash) checksum
      (compileWithCache lower (keyOf astHash calleeSigHash) checksum noCache c inp).cache := by
  have hInj := keyOf_injective hAst hSig
  unfold compileWithCache
  cases noCache
  · simp only [Bool.false_eq_true, ↓reduceIte]
    cases hLook : cacheLookup c (keyOf astHash calleeSigHash inp) with
    | none => exact cachePut_preserves_sound hInj hSound inp
    | some e =>
        simp only
        cases hDec : decodeEntry checksum e with
        | none => exact cachePut_preserves_sound hInj hSound inp
        | some _ => exact hSound
  · exact hSound
/-- **Warm-Cache Hit & Idempotency**: second compile of `inp` always hits and preserves cache. -/
theorem second_compile_hits_and_idempotent
    {c : IncrCache IrFunc} (hSound : CacheSound lower keyFn checksum c)
    (inp : FnLowerInput Ast CalleeSig) :
    let r₁ := compileWithCache lower keyFn checksum false c inp
    let r₂ := compileWithCache lower keyFn checksum false r₁.cache inp
    r₂.event = CacheEvent.hit ∧ r₂.ir = lower inp ∧ r₂.cache = r₁.cache := by
  dsimp only; unfold compileWithCache
  simp only [Bool.false_eq_true, ↓reduceIte]
  cases hLook : cacheLookup c (keyFn inp) with
  | none => simp [cacheLookup_put_same, decode_encode_roundtrip]
  | some e =>
      simp only
      cases hDec : decodeEntry checksum e with
      | none => simp [cacheLookup_put_same, decode_encode_roundtrip]
      | some ir =>
          have hIr : ir = lower inp := hSound (keyFn inp) e ir hLook hDec inp rfl
          simp [hLook, hDec, hIr]
/-- **Fail-Closed Corruption Self-Healing**: corrupt entry recompiles and installs a valid entry. -/
theorem corrupt_entry_fail_closed_heals
    {c : IncrCache IrFunc} {e : CacheEntry IrFunc} (inp : FnLowerInput Ast CalleeSig)
    (hLook : cacheLookup c (keyFn inp) = some e) (hCorrupt : decodeEntry checksum e = none) :
    let r := compileWithCache lower keyFn checksum false c inp
    r.event = CacheEvent.corruptRecompiled ∧ r.ir = lower inp ∧
    (∃ e', cacheLookup r.cache (keyFn inp) = some e' ∧
           decodeEntry checksum e' = some (lower inp)) := by
  dsimp only; unfold compileWithCache
  simp only [Bool.false_eq_true, ↓reduceIte, hLook, hCorrupt, true_and]
  exact ⟨encodeEntry checksum (lower inp),
    cacheLookup_put_same c (keyFn inp) (encodeEntry checksum (lower inp)),
    decode_encode_roundtrip checksum (lower inp)⟩

/-! ## 7. Cache Eviction / GC Soundness Preservation -/
private theorem cacheLookup_evict_some (keep : KeyDigest → Bool) :
    ∀ (c : IncrCache IrFunc) (k : KeyDigest) (e : CacheEntry IrFunc),
      cacheLookup (cacheEvict keep c) k = some e → keep k = true ∧ cacheLookup c k = some e
  | [], _, _, h => by simp [cacheEvict, cacheLookup] at h
  | (k', e') :: rest, k, e, h => by
      unfold cacheEvict at h; simp only [List.filter_cons] at h
      cases hKeep : keep k' with
      | true =>
          simp only [hKeep, ↓reduceIte, cacheLookup] at h
          by_cases hEq : k' = k
          · subst hEq; simp only [↓reduceIte] at h
            exact ⟨hKeep, by simp [cacheLookup, h]⟩
          · simp only [hEq, ↓reduceIte] at h
            have ih := cacheLookup_evict_some keep rest k e h
            exact ⟨ih.1, by simp [cacheLookup, hEq, ih.2]⟩
      | false =>
          simp only [hKeep] at h
          have ih := cacheLookup_evict_some keep rest k e h
          have hNe : k' ≠ k := fun hEq => by
            subst hEq; rw [hKeep] at ih; exact Bool.false_ne_true ih.1
          exact ⟨ih.1, by simp [cacheLookup, hNe, ih.2]⟩
theorem cacheEvict_preserves_sound (keep : KeyDigest → Bool) {c : IncrCache IrFunc}
    (hSound : CacheSound lower keyFn checksum c) :
    CacheSound lower keyFn checksum (cacheEvict keep c) := fun k e ir hLook hDec inp hKey =>
  hSound k e ir (cacheLookup_evict_some keep c k e hLook).2 hDec inp hKey

end CacheSoundness

/-! ## 8. Multi-Function Workspace Batch Soundness & Telemetry Accounting -/
structure CacheStats where
  hits : Nat := 0
  misses : Nat := 0
  corruptRecompiled : Nat := 0
  bypassed : Nat := 0
  deriving DecidableEq, Repr
def CacheStats.total (s : CacheStats) : Nat := s.hits + s.misses + s.corruptRecompiled + s.bypassed
def CacheStats.record (s : CacheStats) : CacheEvent → CacheStats
  | CacheEvent.hit => { s with hits := s.hits + 1 }
  | CacheEvent.miss => { s with misses := s.misses + 1 }
  | CacheEvent.corruptRecompiled => { s with corruptRecompiled := s.corruptRecompiled + 1 }
  | CacheEvent.bypassed => { s with bypassed := s.bypassed + 1 }
theorem CacheStats.total_record (s : CacheStats) (ev : CacheEvent) :
    (s.record ev).total = s.total + 1 := by cases ev <;> simp [CacheStats.record, CacheStats.total] <;> omega
structure BatchOut (IrFunc : Type) where
  irs : List IrFunc
  cache : IncrCache IrFunc
  stats : CacheStats
  deriving Repr
def compileBatch {Ast CalleeSig IrFunc : Type}
    (lower : FnLowerInput Ast CalleeSig → IrFunc)
    (keyFn : FnLowerInput Ast CalleeSig → KeyDigest) (checksum : IrFunc → Nat)
    (noCache : Bool) (c : IncrCache IrFunc) (stats : CacheStats) :
    List (FnLowerInput Ast CalleeSig) → BatchOut IrFunc
  | [] => { irs := [], cache := c, stats := stats }
  | inp :: rest =>
      let step := compileWithCache lower keyFn checksum noCache c inp
      let tail := compileBatch lower keyFn checksum noCache step.cache (stats.record step.event) rest
      { irs := step.ir :: tail.irs, cache := tail.cache, stats := tail.stats }
/-- **End-to-End Workspace Batch Soundness**: exact IR equivalence, cache preservation, and telemetry. -/
theorem compileBatch_sound_and_equiv {Ast CalleeSig IrFunc : Type}
    {lower : FnLowerInput Ast CalleeSig → IrFunc}
    {astHash : Ast → Nat} {calleeSigHash : List CalleeSig → Nat} {checksum : IrFunc → Nat}
    (hAst : Injective astHash) (hSig : Injective calleeSigHash) (noCache : Bool) :
    ∀ (inputs : List (FnLowerInput Ast CalleeSig)) (c : IncrCache IrFunc) (stats : CacheStats),
      CacheSound lower (keyOf astHash calleeSigHash) checksum c →
      let out := compileBatch lower (keyOf astHash calleeSigHash) checksum noCache c stats inputs
      out.irs = inputs.map lower ∧
      CacheSound lower (keyOf astHash calleeSigHash) checksum out.cache ∧
      out.stats.total = stats.total + inputs.length
  | [], c, stats, hSound => by simp [compileBatch, hSound]
  | inp :: rest, c, stats, hSound => by
      dsimp only [compileBatch]
      let step := compileWithCache lower (keyOf astHash calleeSigHash) checksum noCache c inp
      have hStepIr : step.ir = lower inp := compileWithCache_ir_eq_fresh hSound noCache inp
      have hStepSound := compileWithCache_preserves_sound hAst hSig hSound noCache inp
      have ih := compileBatch_sound_and_equiv hAst hSig noCache rest
        step.cache (stats.record step.event) hStepSound
      obtain ⟨hIrs, hCache, hTot⟩ := ih
      refine ⟨by simp [step, hStepIr, hIrs], hCache, ?_⟩
      rw [hTot, CacheStats.total_record]; simp only [List.length_cons]; omega
/-- Corollary: compiling from a cold cache matches fresh lowering and yields a sound warm cache. -/
theorem cold_compileBatch_eq_fresh {Ast CalleeSig IrFunc : Type}
    {lower : FnLowerInput Ast CalleeSig → IrFunc}
    {astHash : Ast → Nat} {calleeSigHash : List CalleeSig → Nat} {checksum : IrFunc → Nat}
    (hAst : Injective astHash) (hSig : Injective calleeSigHash)
    (noCache : Bool) (inputs : List (FnLowerInput Ast CalleeSig)) :
    let out := compileBatch lower (keyOf astHash calleeSigHash) checksum
                 noCache emptyCache {} inputs
    out.irs = inputs.map lower ∧
    CacheSound lower (keyOf astHash calleeSigHash) checksum out.cache ∧
    out.stats.total = inputs.length := by
  have h := compileBatch_sound_and_equiv (lower := lower) (checksum := checksum)
              hAst hSig noCache inputs emptyCache {} (emptyCache_sound _ _ _)
  simpa [CacheStats.total] using h

end Zed.S1IncrCacheSound
