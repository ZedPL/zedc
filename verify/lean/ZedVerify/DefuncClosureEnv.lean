/-
  ZedVerify.DefuncClosureEnv — Zero-Trust Lean 4 (`--trust=0`) Formal Proof:
  Closure Defunctionalization Capture-Layout Safety & Beta-Equivalence:
  (1) Asymmetric multi-variant capture-layout safety (prefix-sum packed
      `ClosureEnv` & deduplicated forwarded-value table `FwdEnv` + `capPos`,
      preventing OOB capture indexing across differing capture arities, plus
      inactive-slot non-interference),
  (2) Tag-dispatch totality over closed-set switches (`2 ≤ K ≤ 4` tags) and
      fail-closed negative controls (OOB tag, truncated env, OOB `capPos`,
      parameter-arity mismatch),
  (3) Exact call-vs-dispatch beta-equivalence (single-step packed env,
      deduplicated `FwdEnv`, and multi-step compositional closure pipelines)
      preserving `ok`, `fail` atom, and `@fuel`.
-/
namespace ZedVerify.DefuncClosureEnv
def MAX_SWITCH_TAGS : Nat := 4
inductive Outcome (α : Type) where
  | ok (val : α) (fuelLeft : Nat) | fail (atom : Nat) (fuelLeft : Nat) | outOfFuel
  deriving Repr, DecidableEq
def Outcome.bind {α β : Type} : Outcome α → (α → Nat → Outcome β) → Outcome β
  | .ok v f, k => k v f | .fail a f, _ => .fail a f | .outOfFuel, _ => .outOfFuel

/-! ## 1. Asymmetric Multi-Variant Packed `ClosureEnv` Capture-Layout Safety -/
def envWidth : List Nat → Nat
  | [] => 0 | a :: rest => a + envWidth rest
def slotOffset : List Nat → Nat → Nat
  | [], _ => 0 | _, 0 => 0 | a :: rest, v + 1 => a + slotOffset rest v
def sliceEnvSafe (env : List Int) (off : Nat) : Nat → Option (List Int)
  | 0 => some []
  | len + 1 =>
      match env[off]?, sliceEnvSafe env (off + 1) len with
      | some v, some rest => some (v :: rest) | _, _ => none
def packEnv (arities : List Nat) (activeTag : Nat) (activeCaps defaults : List Int) : List Int :=
  (List.range (envWidth arities)).map (fun slot =>
    let off := slotOffset arities activeTag
    let arity := arities.getD activeTag 0
    if off ≤ slot ∧ slot < off + arity then activeCaps.getD (slot - off) 0
    else defaults.getD slot 0)
def writeSlot (env : List Int) (idx : Nat) (val : Int) : List Int := env.set idx val
theorem slot_offset_add_arity_le (arities : List Nat) (v : Nat) (hv : v < arities.length) :
    slotOffset arities v + arities[v]'hv ≤ envWidth arities := by
  induction arities generalizing v with
  | nil => simp at hv
  | cons a rest ih => cases v with
      | zero => simp only [slotOffset, envWidth, List.getElem_cons_zero]; omega
      | succ v' =>
          have hsub := ih v' (Nat.lt_of_succ_lt_succ hv)
          simp only [slotOffset, envWidth, List.getElem_cons_succ]; omega
/-- info: 'ZedVerify.DefuncClosureEnv.slot_offset_add_arity_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.DefuncClosureEnv.slot_offset_add_arity_le
theorem asymmetric_capture_index_in_bounds (arities : List Nat) (v c : Nat)
    (hv : v < arities.length) (hc : c < arities[v]'hv) :
    slotOffset arities v + c < envWidth arities := by
  have hle := slot_offset_add_arity_le arities v hv; omega
/-- info: 'ZedVerify.DefuncClosureEnv.asymmetric_capture_index_in_bounds' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.DefuncClosureEnv.asymmetric_capture_index_in_bounds
theorem slot_offset_monotone (arities : List Nat) (v₁ v₂ : Nat)
    (h12 : v₁ < v₂) (h2 : v₂ < arities.length) :
    slotOffset arities v₁ + arities[v₁]'(Nat.lt_trans h12 h2) ≤ slotOffset arities v₂ := by
  induction arities generalizing v₁ v₂ with
  | nil => simp at h2
  | cons a rest ih => cases v₁ with
      | zero => cases v₂ with
          | zero => omega
          | succ v₂' => simp only [slotOffset, List.getElem_cons_zero]; omega
      | succ v₁' => cases v₂ with
          | zero => omega
          | succ v₂' =>
              have hsub := ih v₁' v₂' (Nat.lt_of_succ_lt_succ h12) (Nat.lt_of_succ_lt_succ h2)
              simp only [slotOffset, List.getElem_cons_succ]; omega
/-- info: 'ZedVerify.DefuncClosureEnv.slot_offset_monotone' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.DefuncClosureEnv.slot_offset_monotone
theorem asymmetric_variant_ranges_disjoint (arities : List Nat) (v₁ v₂ c₁ c₂ : Nat)
    (h12 : v₁ < v₂) (h2 : v₂ < arities.length)
    (hc₁ : c₁ < arities[v₁]'(Nat.lt_trans h12 h2)) :
    slotOffset arities v₁ + c₁ < slotOffset arities v₂ + c₂ := by
  have hmono := slot_offset_monotone arities v₁ v₂ h12 h2; omega
/-- info: 'ZedVerify.DefuncClosureEnv.asymmetric_variant_ranges_disjoint' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.DefuncClosureEnv.asymmetric_variant_ranges_disjoint
theorem slice_env_safe_total_in_bounds (env : List Int) (off len : Nat)
    (hb : off + len ≤ env.length) :
    ∃ caps, sliceEnvSafe env off len = some caps ∧
      ∃ (hlen : caps.length = len),
      ∀ (i : Nat) (hi : i < len), caps[i]'(hlen ▸ hi) = env[off + i]'(by omega) := by
  induction len generalizing off with
  | zero => exact ⟨[], rfl, rfl, fun i hi => by omega⟩
  | succ len' ih =>
      have hhead : off < env.length := by omega
      obtain ⟨rest, hrest, hlen, hget⟩ := ih (off + 1) (by omega)
      refine ⟨env[off]'hhead :: rest, ?_, by simp [hlen], ?_⟩
      · simp [sliceEnvSafe, List.getElem?_eq_getElem hhead, hrest]
      · intro i hi; cases i with
        | zero => simp
        | succ i' =>
            have hidx : off + 1 + i' = off + (i' + 1) := by omega
            simpa [hidx] using hget i' (by omega)
/-- info: 'ZedVerify.DefuncClosureEnv.slice_env_safe_total_in_bounds' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.DefuncClosureEnv.slice_env_safe_total_in_bounds
theorem slice_env_safe_oob_none (env : List Int) (off len : Nat)
    (hlen : 0 < len) (hoob : env.length < off + len) :
    sliceEnvSafe env off len = none := by
  induction len generalizing off with
  | zero => omega
  | succ len' ih =>
      simp only [sliceEnvSafe]
      by_cases hhead : off < env.length
      · have hrest := ih (off + 1) (by omega) (by omega)
        simp [List.getElem?_eq_getElem hhead, hrest]
      · have hge : env.length ≤ off := by omega
        simp [List.getElem?_eq_none hge]
/-- info: 'ZedVerify.DefuncClosureEnv.slice_env_safe_oob_none' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.DefuncClosureEnv.slice_env_safe_oob_none
theorem pack_env_len (arities : List Nat) (tag : Nat) (caps defaults : List Int) :
    (packEnv arities tag caps defaults).length = envWidth arities := by simp [packEnv]
/-- info: 'ZedVerify.DefuncClosureEnv.pack_env_len' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.DefuncClosureEnv.pack_env_len
theorem pack_env_roundtrip (arities : List Nat) (activeTag : Nat)
    (activeCaps defaults : List Int)
    (hv : activeTag < arities.length) (hcaps : activeCaps.length = arities[activeTag]'hv) :
    sliceEnvSafe (packEnv arities activeTag activeCaps defaults)
      (slotOffset arities activeTag) (arities[activeTag]'hv) = some activeCaps := by
  have hbound : slotOffset arities activeTag + arities[activeTag]'hv ≤
      (packEnv arities activeTag activeCaps defaults).length := by
    rw [pack_env_len]; exact slot_offset_add_arity_le arities activeTag hv
  obtain ⟨caps, hsome, hlen, hget⟩ := slice_env_safe_total_in_bounds
    (packEnv arities activeTag activeCaps defaults)
    (slotOffset arities activeTag) (arities[activeTag]'hv) hbound
  rw [hsome]; congr 1
  apply List.ext_getElem (by omega)
  intro i hi1 hi2; rw [hget i (by omega)]
  have harity_eq : arities.getD activeTag 0 = arities[activeTag]'hv := by
    simp [List.getD, List.getElem?_eq_getElem hv]
  have hsub : slotOffset arities activeTag + i - slotOffset arities activeTag = i := by omega
  have hcond : slotOffset arities activeTag ≤ slotOffset arities activeTag + i ∧
      slotOffset arities activeTag + i <
        slotOffset arities activeTag + arities[activeTag]'hv := by omega
  simp only [packEnv, List.getElem_map, List.getElem_range, harity_eq, hsub]
  simp [hcond, List.getElem?_eq_getElem hi2]
/-- info: 'ZedVerify.DefuncClosureEnv.pack_env_roundtrip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.DefuncClosureEnv.pack_env_roundtrip
theorem overwrite_inactive_slot_noninterference (env : List Int) (off len idx : Nat) (val : Int)
    (hout : idx < off ∨ off + len ≤ idx) :
    sliceEnvSafe (writeSlot env idx val) off len = sliceEnvSafe env off len := by
  induction len generalizing off with
  | zero => rfl
  | succ len' ih =>
      have hget : (writeSlot env idx val)[off]? = env[off]? := by
        unfold writeSlot; rw [List.getElem?_set_ne (by omega)]
      simp only [sliceEnvSafe, hget, ih (off + 1) (by omega)]
/-- info: 'ZedVerify.DefuncClosureEnv.overwrite_inactive_slot_noninterference' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.DefuncClosureEnv.overwrite_inactive_slot_noninterference

/-! ## 2. Deduplicated Forwarded-Value Table (`FwdEnv` + `capPos`) Layout Safety -/
def gatherByPositions (fwdVals : List Int) : List Nat → Option (List Int)
  | [] => some []
  | p :: ps =>
      match fwdVals[p]?, gatherByPositions fwdVals ps with
      | some v, some rest => some (v :: rest) | _, _ => none
def ValidFwdPos (fwdVals : List Int) (pos : List Nat) (expected : List Int) : Prop :=
  ∃ (hlen : pos.length = expected.length),
    ∀ (j : Nat) (hj : j < pos.length),
      ∃ (hp : pos[j]'hj < fwdVals.length), fwdVals[pos[j]'hj]'hp = expected[j]'(hlen ▸ hj)
theorem gather_by_positions_exact (fwdVals : List Int) (pos : List Nat) (expected : List Int)
    (hvalid : ValidFwdPos fwdVals pos expected) :
    gatherByPositions fwdVals pos = some expected := by
  induction pos generalizing expected with
  | nil => obtain ⟨hlen, _⟩ := hvalid; cases expected with | nil => rfl | cons _ _ => simp at hlen
  | cons p ps ih =>
      obtain ⟨hlen, hmatch⟩ := hvalid
      cases expected with
      | nil => simp at hlen
      | cons e es =>
          have ⟨hp, hpeq⟩ := hmatch 0 (by simp)
          simp only [List.getElem_cons_zero] at hp hpeq
          have hsub : ValidFwdPos fwdVals ps es := by
            refine ⟨by simpa using hlen, fun j hj => ?_⟩
            simpa using hmatch (j + 1) (Nat.succ_lt_succ hj)
          simp only [gatherByPositions, List.getElem?_eq_getElem hp, hpeq, ih es hsub]
/-- info: 'ZedVerify.DefuncClosureEnv.gather_by_positions_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.DefuncClosureEnv.gather_by_positions_exact
theorem gather_by_positions_oob_none (fwdVals : List Int) (pos : List Nat)
    (hoob : ∃ p ∈ pos, fwdVals.length ≤ p) :
    gatherByPositions fwdVals pos = none := by
  induction pos with
  | nil => obtain ⟨_, hmem, _⟩ := hoob; simp at hmem
  | cons p ps ih =>
      simp only [gatherByPositions]; obtain ⟨q, hmem, hge⟩ := hoob
      rcases List.mem_cons.mp hmem with rfl | htail
      · simp [List.getElem?_eq_none hge]
      · have hrest := ih ⟨q, htail, hge⟩; cases fwdVals[p]? <;> simp [hrest]
/-- info: 'ZedVerify.DefuncClosureEnv.gather_by_positions_oob_none' depends on axioms: [propext] -/
#guard_msgs in #print axioms ZedVerify.DefuncClosureEnv.gather_by_positions_oob_none
def ValidFwdTable (callArity : Nat) (fwdVals : List Int)
    (variantCaps : List (List Int)) (capPosTable : List (List Nat)) : Prop :=
  callArity ≤ fwdVals.length ∧
  ∃ (hlen : capPosTable.length = variantCaps.length),
    ∀ (v : Nat) (hv : v < capPosTable.length),
      ValidFwdPos fwdVals (capPosTable[v]'hv) (variantCaps[v]'(hlen ▸ hv))
theorem fwd_table_dedup_layout_safe (callArity : Nat) (fwdVals : List Int)
    (variantCaps : List (List Int)) (capPosTable : List (List Nat)) (tag : Nat)
    (htable : ValidFwdTable callArity fwdVals variantCaps capPosTable)
    (htag : tag < capPosTable.length) :
    gatherByPositions fwdVals (capPosTable[tag]'htag) =
      some (variantCaps[tag]'(htable.2.1 ▸ htag)) :=
  gather_by_positions_exact fwdVals _ _ (htable.2.2 tag htag)
/-- info: 'ZedVerify.DefuncClosureEnv.fwd_table_dedup_layout_safe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.DefuncClosureEnv.fwd_table_dedup_layout_safe

/-! ## 3. Tag-Dispatch Totality & Exact Call-vs-Dispatch Beta-Equivalence -/
structure ClosureSpec where
  paramArity : Nat
  capArity : Nat
  body : List Int → List Int → Nat → Outcome Int
structure BoxedClosure where
  spec : ClosureSpec
  captures : List Int
def evalCall (cl : BoxedClosure) (args : List Int) (fuel : Nat) : Option (Outcome Int) :=
  if args.length = cl.spec.paramArity ∧ cl.captures.length = cl.spec.capArity then
    some (cl.spec.body args cl.captures fuel)
  else none
def dispatchPacked (table : List ClosureSpec) (tag : Nat) (env args : List Int)
    (fuel : Nat) : Option (Outcome Int) :=
  if 2 ≤ table.length ∧ table.length ≤ MAX_SWITCH_TAGS then
    match table[tag]? with
    | none => none
    | some spec =>
        if args.length = spec.paramArity then
          let arities := table.map ClosureSpec.capArity
          match sliceEnvSafe env (slotOffset arities tag) spec.capArity with
          | none => none | some caps => some (spec.body args caps fuel)
        else none
  else none
def dispatchFwd (table : List ClosureSpec) (capPosTable : List (List Nat))
    (tag : Nat) (fwdVals : List Int) (callArity fuel : Nat) : Option (Outcome Int) :=
  if 2 ≤ table.length ∧ table.length ≤ MAX_SWITCH_TAGS then
    if callArity ≤ fwdVals.length then
      match table[tag]?, capPosTable[tag]? with
      | some spec, some pos =>
          if callArity = spec.paramArity ∧ pos.length = spec.capArity then
            match gatherByPositions fwdVals pos with
            | none => none | some caps => some (spec.body (fwdVals.take callArity) caps fuel)
          else none
      | _, _ => none
    else none
  else none
theorem dispatch_packed_total (table : List ClosureSpec) (tag : Nat)
    (env args : List Int) (fuel : Nat)
    (hk : 2 ≤ table.length ∧ table.length ≤ MAX_SWITCH_TAGS) (htag : tag < table.length)
    (henv : env.length = envWidth (table.map ClosureSpec.capArity))
    (hargs : args.length = (table[tag]'htag).paramArity) :
    ∃ out, dispatchPacked table tag env args fuel = some out := by
  let arities := table.map ClosureSpec.capArity
  have htag_ar : tag < arities.length := by simpa [arities] using htag
  have har_eq : arities[tag]'htag_ar = (table[tag]'htag).capArity := by simp [arities]
  have hbound : slotOffset arities tag + (table[tag]'htag).capArity ≤ env.length := by
    rw [henv, ← har_eq]; exact slot_offset_add_arity_le arities tag htag_ar
  obtain ⟨caps, hslice, _, _⟩ :=
    slice_env_safe_total_in_bounds env (slotOffset arities tag) (table[tag]'htag).capArity hbound
  refine ⟨(table[tag]'htag).body args caps fuel, ?_⟩
  simp only [dispatchPacked, hk, and_self, ↓reduceIte, List.getElem?_eq_getElem htag, hargs]
  simp only [arities] at hslice; rw [hslice]
/-- info: 'ZedVerify.DefuncClosureEnv.dispatch_packed_total' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.DefuncClosureEnv.dispatch_packed_total
theorem call_vs_dispatch_packed_beta_equiv (table : List ClosureSpec) (tag : Nat)
    (activeCaps defaults args : List Int) (fuel : Nat)
    (hk : 2 ≤ table.length ∧ table.length ≤ MAX_SWITCH_TAGS) (htag : tag < table.length)
    (hcaps : activeCaps.length = (table[tag]'htag).capArity)
    (hargs : args.length = (table[tag]'htag).paramArity) :
    let arities := table.map ClosureSpec.capArity
    let env := packEnv arities tag activeCaps defaults
    dispatchPacked table tag env args fuel =
      evalCall { spec := table[tag]'htag, captures := activeCaps } args fuel := by
  intro arities env
  have htag_ar : tag < arities.length := by simpa [arities] using htag
  have har_eq : arities[tag]'htag_ar = (table[tag]'htag).capArity := by simp [arities]
  have hround := pack_env_roundtrip arities tag activeCaps defaults htag_ar
    (by simpa [har_eq] using hcaps)
  have hslice : sliceEnvSafe env (slotOffset arities tag) (table[tag]'htag).capArity =
      some activeCaps := by simpa [env, arities, har_eq] using hround
  simp only [dispatchPacked, evalCall, hk, hargs, hcaps, and_self, ↓reduceIte,
    List.getElem?_eq_getElem htag]
  simp only [arities] at hslice; rw [hslice]
/--
info: 'ZedVerify.DefuncClosureEnv.call_vs_dispatch_packed_beta_equiv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms ZedVerify.DefuncClosureEnv.call_vs_dispatch_packed_beta_equiv
theorem dispatch_packed_inactive_slot_frame (table : List ClosureSpec) (tag idx : Nat)
    (val : Int) (env args : List Int) (fuel : Nat) (htag : tag < table.length)
    (hout : idx < slotOffset (table.map ClosureSpec.capArity) tag ∨
      slotOffset (table.map ClosureSpec.capArity) tag + (table[tag]'htag).capArity ≤ idx) :
    dispatchPacked table tag (writeSlot env idx val) args fuel =
      dispatchPacked table tag env args fuel := by
  unfold dispatchPacked; split
  · simp only [List.getElem?_eq_getElem htag]; split
    · rw [overwrite_inactive_slot_noninterference env _ _ idx val hout]
    · rfl
  · rfl
/-- info: 'ZedVerify.DefuncClosureEnv.dispatch_packed_inactive_slot_frame' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.DefuncClosureEnv.dispatch_packed_inactive_slot_frame
theorem call_vs_dispatch_fwd_beta_equiv (table : List ClosureSpec)
    (variantCaps : List (List Int)) (capPosTable : List (List Nat))
    (tag : Nat) (args dedupCaps : List Int) (fuel : Nat)
    (hk : 2 ≤ table.length ∧ table.length ≤ MAX_SWITCH_TAGS)
    (htag : tag < table.length) (htlen : capPosTable.length = table.length)
    (hvalid : ValidFwdTable args.length (args ++ dedupCaps) variantCaps capPosTable)
    (hargs : args.length = (table[tag]'htag).paramArity)
    (hcaps : (variantCaps[tag]'(hvalid.2.1 ▸ (htlen.symm ▸ htag))).length =
      (table[tag]'htag).capArity) :
    dispatchFwd table capPosTable tag (args ++ dedupCaps) args.length fuel =
      evalCall { spec := table[tag]'htag,
                 captures := variantCaps[tag]'(hvalid.2.1 ▸ (htlen.symm ▸ htag)) } args fuel := by
  have htag_pos : tag < capPosTable.length := htlen.symm ▸ htag
  have hgather := fwd_table_dedup_layout_safe args.length (args ++ dedupCaps)
    variantCaps capPosTable tag hvalid htag_pos
  have hpos_len : (capPosTable[tag]'htag_pos).length = (table[tag]'htag).capArity :=
    (hvalid.2.2 tag htag_pos).1.trans hcaps
  have hle_fwd : args.length ≤ (args ++ dedupCaps).length := by simp
  simp only [dispatchFwd, evalCall, hk, hle_fwd, hpos_len, hcaps, ← hargs,
    List.getElem?_eq_getElem htag, List.getElem?_eq_getElem htag_pos, hgather,
    List.take_left, and_self, ↓reduceIte]
/-- info: 'ZedVerify.DefuncClosureEnv.call_vs_dispatch_fwd_beta_equiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.DefuncClosureEnv.call_vs_dispatch_fwd_beta_equiv
theorem dispatch_fwd_total (table : List ClosureSpec)
    (variantCaps : List (List Int)) (capPosTable : List (List Nat))
    (tag : Nat) (args dedupCaps : List Int) (fuel : Nat)
    (hk : 2 ≤ table.length ∧ table.length ≤ MAX_SWITCH_TAGS)
    (htag : tag < table.length) (htlen : capPosTable.length = table.length)
    (hvalid : ValidFwdTable args.length (args ++ dedupCaps) variantCaps capPosTable)
    (hargs : args.length = (table[tag]'htag).paramArity)
    (hcaps : (variantCaps[tag]'(hvalid.2.1 ▸ (htlen.symm ▸ htag))).length =
      (table[tag]'htag).capArity) :
    ∃ out, dispatchFwd table capPosTable tag (args ++ dedupCaps) args.length fuel = some out := by
  rw [call_vs_dispatch_fwd_beta_equiv table variantCaps capPosTable tag args dedupCaps fuel
    hk htag htlen hvalid hargs hcaps]
  simp [evalCall, hargs, hcaps]
/-- info: 'ZedVerify.DefuncClosureEnv.dispatch_fwd_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.DefuncClosureEnv.dispatch_fwd_total

/-! ## 4. Compositional Multi-Step Pipeline Beta-Equivalence -/
structure DispatchStep where
  table : List ClosureSpec
  tag : Nat
  activeCaps : List Int
  defaults : List Int
  extraArgs : List Int
def evalCallPipeline : List (BoxedClosure × List Int) → Int → Nat → Option (Outcome Int)
  | [], acc, fuel => some (.ok acc fuel)
  | (cl, extra) :: rest, acc, fuel =>
      match evalCall cl (acc :: extra) fuel with
      | none => none | some (.ok v f) => evalCallPipeline rest v f
      | some (.fail a f) => some (.fail a f) | some .outOfFuel => some .outOfFuel
def evalDispatchPipeline : List DispatchStep → Int → Nat → Option (Outcome Int)
  | [], acc, fuel => some (.ok acc fuel)
  | s :: rest, acc, fuel =>
      let env := packEnv (s.table.map ClosureSpec.capArity) s.tag s.activeCaps s.defaults
      match dispatchPacked s.table s.tag env (acc :: s.extraArgs) fuel with
      | none => none | some (.ok v f) => evalDispatchPipeline rest v f
      | some (.fail a f) => some (.fail a f) | some .outOfFuel => some .outOfFuel
def StepValid (s : DispatchStep) : Prop :=
  (2 ≤ s.table.length ∧ s.table.length ≤ MAX_SWITCH_TAGS) ∧
  ∃ (htag : s.tag < s.table.length),
    s.activeCaps.length = (s.table[s.tag]'htag).capArity ∧
    s.extraArgs.length + 1 = (s.table[s.tag]'htag).paramArity
def stepToBoxed (s : DispatchStep) : BoxedClosure × List Int :=
  match s.table[s.tag]? with
  | some spec => ({ spec := spec, captures := s.activeCaps }, s.extraArgs)
  | none => ({ spec := { paramArity := 0, capArity := 0, body := fun _ _ _ => .outOfFuel },
               captures := [] }, s.extraArgs)
theorem pipeline_call_vs_dispatch_beta_equiv
    (steps : List DispatchStep) (acc : Int) (fuel : Nat)
    (hvalid : ∀ s ∈ steps, StepValid s) :
    evalDispatchPipeline steps acc fuel = evalCallPipeline (steps.map stepToBoxed) acc fuel := by
  induction steps generalizing acc fuel with
  | nil => rfl
  | cons s rest ih =>
      obtain ⟨hk, htag, hcaps, hargs⟩ := hvalid s (by simp)
      have harg_cons : (acc :: s.extraArgs).length = (s.table[s.tag]'htag).paramArity := by
        simpa [List.length_cons] using hargs
      have hbeta := call_vs_dispatch_packed_beta_equiv s.table s.tag s.activeCaps s.defaults
        (acc :: s.extraArgs) fuel hk htag hcaps harg_cons
      simp only [evalDispatchPipeline, List.map_cons, stepToBoxed,
        List.getElem?_eq_getElem htag, evalCallPipeline]
      rw [hbeta]
      cases evalCall { spec := s.table[s.tag]'htag, captures := s.activeCaps }
        (acc :: s.extraArgs) fuel with
      | none => rfl
      | some out => cases out with
          | ok v f => exact ih v f (fun t ht => hvalid t (by simp [ht]))
          | fail _ _ => rfl | outOfFuel => rfl
/--
info: 'ZedVerify.DefuncClosureEnv.pipeline_call_vs_dispatch_beta_equiv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms ZedVerify.DefuncClosureEnv.pipeline_call_vs_dispatch_beta_equiv

/-! ## 5. Fail-Closed Negative Controls & Concrete 4-Variant Witness -/
theorem dispatch_packed_tag_oob_fails_closed (table : List ClosureSpec) (tag : Nat)
    (env args : List Int) (fuel : Nat)
    (hbad : table.length < 2 ∨ MAX_SWITCH_TAGS < table.length ∨ table.length ≤ tag) :
    dispatchPacked table tag env args fuel = none := by
  unfold dispatchPacked MAX_SWITCH_TAGS at *
  rcases hbad with h1 | h2 | h3
  · have : ¬ (2 ≤ table.length ∧ table.length ≤ 4) := by omega
    simp [this]
  · have : ¬ (2 ≤ table.length ∧ table.length ≤ 4) := by omega
    simp [this]
  · split
    · simp [List.getElem?_eq_none h3]
    · rfl
/-- info: 'ZedVerify.DefuncClosureEnv.dispatch_packed_tag_oob_fails_closed' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.DefuncClosureEnv.dispatch_packed_tag_oob_fails_closed
theorem dispatch_packed_truncated_env_fails_closed (table : List ClosureSpec) (tag : Nat)
    (env args : List Int) (fuel : Nat) (htag : tag < table.length)
    (hcap_pos : 0 < (table[tag]'htag).capArity)
    (htrunc : env.length < slotOffset (table.map ClosureSpec.capArity) tag +
      (table[tag]'htag).capArity) :
    dispatchPacked table tag env args fuel = none := by
  unfold dispatchPacked; split
  · simp only [List.getElem?_eq_getElem htag]; split
    · rw [slice_env_safe_oob_none env _ _ hcap_pos htrunc]
    · rfl
  · rfl
/-- info: 'ZedVerify.DefuncClosureEnv.dispatch_packed_truncated_env_fails_closed' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.DefuncClosureEnv.dispatch_packed_truncated_env_fails_closed
theorem dispatch_packed_arity_mismatch_fails_closed (table : List ClosureSpec) (tag : Nat)
    (env args : List Int) (fuel : Nat) (htag : tag < table.length)
    (hbad : args.length ≠ (table[tag]'htag).paramArity) :
    dispatchPacked table tag env args fuel = none := by
  unfold dispatchPacked; split
  · simp [List.getElem?_eq_getElem htag, hbad]
  · rfl
/-- info: 'ZedVerify.DefuncClosureEnv.dispatch_packed_arity_mismatch_fails_closed' depends on axioms: [propext] -/
#guard_msgs in #print axioms ZedVerify.DefuncClosureEnv.dispatch_packed_arity_mismatch_fails_closed
theorem dispatch_fwd_oob_pos_fails_closed (table : List ClosureSpec)
    (capPosTable : List (List Nat)) (tag : Nat) (fwdVals : List Int)
    (callArity fuel : Nat) (htag_pos : tag < capPosTable.length)
    (hoob : ∃ p ∈ capPosTable[tag]'htag_pos, fwdVals.length ≤ p) :
    dispatchFwd table capPosTable tag fwdVals callArity fuel = none := by
  unfold dispatchFwd; split
  · split
    · cases table[tag]? with
      | none => simp
      | some spec =>
          simp only [List.getElem?_eq_getElem htag_pos]; split
          · rw [gather_by_positions_oob_none fwdVals (capPosTable[tag]'htag_pos) hoob]
          · rfl
    · rfl
  · rfl
/-- info: 'ZedVerify.DefuncClosureEnv.dispatch_fwd_oob_pos_fails_closed' depends on axioms: [propext] -/
#guard_msgs in #print axioms ZedVerify.DefuncClosureEnv.dispatch_fwd_oob_pos_fails_closed
def asymTable4 : List ClosureSpec :=
  [ { paramArity := 1, capArity := 0,
      body := fun args _ fuel => if fuel == 0 then .outOfFuel else .ok (args.getD 0 0 + 1) (fuel - 1) },
    { paramArity := 1, capArity := 3,
      body := fun args caps fuel =>
        if fuel < 2 then .outOfFuel
        else if caps.getD 2 0 == 0 then .fail 17 (fuel - 2)
        else .ok (args.getD 0 0 * caps.getD 0 0 + caps.getD 1 0) (fuel - 2) },
    { paramArity := 1, capArity := 1,
      body := fun args caps fuel => if fuel == 0 then .outOfFuel else .ok (args.getD 0 0 - caps.getD 0 0) (fuel - 1) },
    { paramArity := 1, capArity := 2,
      body := fun args caps fuel => if fuel == 0 then .outOfFuel else .ok (args.getD 0 0 + caps.getD 0 0 + caps.getD 1 0) (fuel - 1) } ]
theorem concrete_asymmetric_packed_and_fwd_witness :
    let arities := asymTable4.map ClosureSpec.capArity
    let env0 := packEnv arities 0 [] [9, 9, 9, 9, 9, 9]
    let env1 := packEnv arities 1 [3, 5, 1] [9, 9, 9, 9, 9, 9]
    let env1Fail := packEnv arities 1 [3, 5, 0] [9, 9, 9, 9, 9, 9]
    let env2 := packEnv arities 2 [7] [9, 9, 9, 9, 9, 9]
    let env3 := packEnv arities 3 [5, 7] [9, 9, 9, 9, 9, 9]
    let fwdVals : List Int := [10, 3, 5, 1, 7]
    let posTable : List (List Nat) := [[], [1, 2, 3], [4], [2, 4]]
    envWidth arities = 6 ∧
    dispatchPacked asymTable4 0 env0 [10] 5 = some (.ok 11 4) ∧
    dispatchPacked asymTable4 1 env1 [10] 5 = some (.ok 35 3) ∧
    dispatchPacked asymTable4 1 env1Fail [10] 5 = some (.fail 17 3) ∧
    dispatchPacked asymTable4 1 env1 [10] 1 = some .outOfFuel ∧
    dispatchPacked asymTable4 2 env2 [10] 5 = some (.ok 3 4) ∧
    dispatchPacked asymTable4 3 env3 [10] 5 = some (.ok 22 4) ∧
    dispatchFwd asymTable4 posTable 0 fwdVals 1 5 = some (.ok 11 4) ∧
    dispatchFwd asymTable4 posTable 1 fwdVals 1 5 = some (.ok 35 3) ∧
    dispatchFwd asymTable4 posTable 2 fwdVals 1 5 = some (.ok 3 4) ∧
    dispatchFwd asymTable4 posTable 3 fwdVals 1 5 = some (.ok 22 4) ∧
    dispatchPacked asymTable4 4 env0 [10] 5 = none ∧
    dispatchPacked asymTable4 1 [3, 5] [10] 5 = none ∧
    dispatchFwd asymTable4 [[], [1, 2, 99], [4], [2, 4]] 1 fwdVals 1 5 = none := by decide
/--
info: 'ZedVerify.DefuncClosureEnv.concrete_asymmetric_packed_and_fwd_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms ZedVerify.DefuncClosureEnv.concrete_asymmetric_packed_and_fwd_witness
end ZedVerify.DefuncClosureEnv
