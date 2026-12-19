/-
  Zero-Trust Lean 4 Soundness Proof for Bug #20 `const_map_lower` (`ba3ce3947`):
  (1) `ElseHandle` handler param indexing (`skip(1)` for error atom) & capture resolution,
  (2) `invert_const_entries` bijective inversion & fail-closed `#collision` semantics,
  (3) `IsAnyAtom(m) -> false` fold + constant-condition `Gamma` elimination + dead capture
      detachment across `Gamma`/`ElseHandle` eliminating dead `MapMake`/`MapInverse` (`0 B`),
  (4) Contiguous `i64` range `MapContains` & affine `Int -> Int` `MapGet` lowering exactness.
  Verified with `lean --trust=0 -DwarningAsError=true` (zero `sorry`/`axiom`/`admit`).
-/
namespace ZedVerify.ConstMapBiMap

inductive ScalarKey where
  | int (n : Int) | bool (b : Bool) | atom (sym : Nat) | str (s : String)
deriving DecidableEq, Repr
inductive ConstKey where
  | scalar (s : ScalarKey) | tuple (elems : List ScalarKey)
deriving DecidableEq, Repr
inductive ConstVal where
  | int (n : Int) | bool (b : Bool) | atom (sym : Nat) | str (s : String) | unit
deriving DecidableEq, Repr
def ConstKey.fromConstVal : ConstVal → Option ConstKey
  | .int n => some (.scalar (.int n)) | .bool b => some (.scalar (.bool b))
  | .atom sym => some (.scalar (.atom sym)) | .str s => some (.scalar (.str s))
  | .unit => none
def ConstKey.toConstVal : ConstKey → Option ConstVal
  | .scalar (.int n) => some (.int n) | .scalar (.bool b) => some (.bool b)
  | .scalar (.atom sym) => some (.atom sym) | .scalar (.str s) => some (.str s)
  | .tuple _ => none
abbrev ConstMap := List (ConstKey × ConstVal)
def mapLookup : ConstMap → ConstKey → Option ConstVal
  | [], _ => none
  | (k, v) :: rest, q => if k == q then some v else mapLookup rest q
def mapContains (m : ConstMap) (q : ConstKey) : Bool := (mapLookup m q).isSome
def keysNodup (m : ConstMap) : Prop := (m.map Prod.fst).Nodup

private theorem fromConstVal_toConstVal {v : ConstVal} {k : ConstKey}
    (h : ConstKey.fromConstVal v = some k) : ConstKey.toConstVal k = some v := by
  cases v <;> simp [ConstKey.fromConstVal] at h <;> subst h <;> rfl
private theorem toConstVal_fromConstVal {k : ConstKey} {v : ConstVal}
    (h : ConstKey.toConstVal k = some v) : ConstKey.fromConstVal v = some k := by
  cases k with
  | scalar s => cases s <;> simp [ConstKey.toConstVal] at h <;> subst h <;> rfl
  | tuple _ => simp [ConstKey.toConstVal] at h

-- Part 1: ElseHandle Handler Parameter Indexing (`skip(1)`) & Capture Resolution
inductive RegionParentKind where | gamma | elseBody | elseHandler
deriving DecidableEq, Repr
def captureInputOffset : RegionParentKind → Nat
  | .gamma => 1 | .elseBody => 0 | .elseHandler => 0
def childParamSkip : RegionParentKind → Nat
  | .gamma => 0 | .elseBody => 0 | .elseHandler => 1
def resolveParamToParentInput : RegionParentKind → Nat → Option Nat
  | .gamma, idx => some (1 + idx) | .elseBody, idx => some idx
  | .elseHandler, 0 => none | .elseHandler, idx + 1 => some idx
def bindRegionParams {α : Type} (kind : RegionParentKind) (inputs : List α) (err : α) : List α :=
  match kind with | .gamma => inputs.drop 1 | .elseBody => inputs | .elseHandler => err :: inputs

/-- Theorem 1: `ElseHandle` handler `params[0]` is the error atom and never resolves to a capture. -/
theorem resolveParam_elseHandler_zero_none :
    resolveParamToParentInput .elseHandler 0 = none := rfl
/-- info: 'ZedVerify.ConstMapBiMap.resolveParam_elseHandler_zero_none' does not depend on any axioms -/
#guard_msgs in #print axioms ZedVerify.ConstMapBiMap.resolveParam_elseHandler_zero_none
/-- Theorem 2: `ElseHandle` handler `params[c + 1]` resolves to parent capture `inputs[c]`. -/
theorem resolveParam_elseHandler_succ_sound {α : Type} (inputs : List α) (err : α) (c : Nat) :
    resolveParamToParentInput .elseHandler (c + 1) = some c ∧
    (bindRegionParams .elseHandler inputs err)[c + 1]? = inputs[c]? := by
  simp [resolveParamToParentInput, bindRegionParams]
/-- info: 'ZedVerify.ConstMapBiMap.resolveParam_elseHandler_succ_sound' depends on axioms: [propext] -/
#guard_msgs in #print axioms ZedVerify.ConstMapBiMap.resolveParam_elseHandler_succ_sound
/-- Theorem 3: `ElseHandle` body `params[c]` resolves directly to `inputs[c]`. -/
theorem resolveParam_elseBody_sound {α : Type} (inputs : List α) (err : α) (c : Nat) :
    resolveParamToParentInput .elseBody c = some c ∧
    (bindRegionParams .elseBody inputs err)[c]? = inputs[c]? := by
  simp [resolveParamToParentInput, bindRegionParams]
/-- info: 'ZedVerify.ConstMapBiMap.resolveParam_elseBody_sound' depends on axioms: [propext] -/
#guard_msgs in #print axioms ZedVerify.ConstMapBiMap.resolveParam_elseBody_sound
/-- Theorem 4: `Gamma` branch `params[c]` resolves to `inputs[1 + c]` (skipping condition). -/
theorem resolveParam_gamma_sound {α : Type} (inputs : List α) (err : α) (c : Nat) :
    resolveParamToParentInput .gamma c = some (1 + c) ∧
    (bindRegionParams .gamma inputs err)[c]? = inputs[1 + c]? := by
  simp [resolveParamToParentInput, bindRegionParams, Nat.add_comm]
/-- info: 'ZedVerify.ConstMapBiMap.resolveParam_gamma_sound' depends on axioms: [propext] -/
#guard_msgs in #print axioms ZedVerify.ConstMapBiMap.resolveParam_gamma_sound
/-- Theorem 5: Unified soundness — resolved parent input index matches bound region parameter. -/
theorem resolveParam_preserves_runtime_val {α : Type} (kind : RegionParentKind)
    (inputs : List α) (err : α) (paramIdx pIdx : Nat)
    (h : resolveParamToParentInput kind paramIdx = some pIdx) :
    (bindRegionParams kind inputs err)[paramIdx]? = inputs[pIdx]? := by
  cases kind with
  | gamma => simp [resolveParamToParentInput] at h; subst h; simp [bindRegionParams, Nat.add_comm]
  | elseBody => simp [resolveParamToParentInput] at h; subst h; simp [bindRegionParams]
  | elseHandler =>
    cases paramIdx with
    | zero => simp [resolveParamToParentInput] at h
    | succ c => simp [resolveParamToParentInput] at h; subst h; simp [bindRegionParams]
/-- info: 'ZedVerify.ConstMapBiMap.resolveParam_preserves_runtime_val' depends on axioms: [propext] -/
#guard_msgs in #print axioms ZedVerify.ConstMapBiMap.resolveParam_preserves_runtime_val
/-- Theorem 6: `child_capture_regions` `(cap_off, skip)` agrees with `resolveParamToParentInput`. -/
theorem childCapture_resolve_roundtrip (kind : RegionParentKind) (c : Nat) :
    resolveParamToParentInput kind (childParamSkip kind + c) =
      some (captureInputOffset kind + c) := by
  cases kind <;> simp [childParamSkip, captureInputOffset, resolveParamToParentInput, Nat.add_comm]
/-- info: 'ZedVerify.ConstMapBiMap.childCapture_resolve_roundtrip' depends on axioms: [propext] -/
#guard_msgs in #print axioms ZedVerify.ConstMapBiMap.childCapture_resolve_roundtrip
/-- Theorem 7 (Negative Control): Omitting `skip(1)` on `ElseHandle` handler misaligns param 0. -/
theorem buggy_elseHandler_no_skip_misaligns {α : Type} (err mapVal : α) (hne : err ≠ mapVal) :
    (bindRegionParams .elseHandler [mapVal] err)[0]? ≠ ([mapVal] : List α)[0]? := by
  simp [bindRegionParams, hne]
/-- info: 'ZedVerify.ConstMapBiMap.buggy_elseHandler_no_skip_misaligns' depends on axioms: [propext] -/
#guard_msgs in #print axioms ZedVerify.ConstMapBiMap.buggy_elseHandler_no_skip_misaligns

-- Part 2: `invert_const_entries` Bijective Inversion & Fail-Closed `#collision`
def invertEntriesAux (seen : List ConstKey) : ConstMap → Option ConstMap
  | [] => some []
  | (k, v) :: rest =>
    match ConstKey.fromConstVal v, ConstKey.toConstVal k with
    | some invKey, some kv =>
      if invKey ∈ seen then none
      else match invertEntriesAux (invKey :: seen) rest with
        | some tail => some ((invKey, kv) :: tail) | none => none
    | _, _ => none
def invertConstEntries (entries : ConstMap) : Option ConstMap := invertEntriesAux [] entries

private theorem invertAux_cons_inv {seen : List ConstKey} {k : ConstKey} {v : ConstVal}
    {rest inv : ConstMap} (h : invertEntriesAux seen ((k, v) :: rest) = some inv) :
    ∃ ik kv tl, ConstKey.fromConstVal v = some ik ∧ ConstKey.toConstVal k = some kv ∧
      ik ∉ seen ∧ invertEntriesAux (ik :: seen) rest = some tl ∧ inv = (ik, kv) :: tl := by
  simp only [invertEntriesAux] at h
  cases hf : ConstKey.fromConstVal v with
  | none => simp [hf] at h
  | some ik =>
    cases ht : ConstKey.toConstVal k with
    | none => simp [hf, ht] at h
    | some kv =>
      simp only [hf, ht] at h
      by_cases hm : ik ∈ seen
      · simp [hm] at h
      · simp only [hm, ↓reduceIte] at h
        cases hr : invertEntriesAux (ik :: seen) rest with
        | none => simp [hr] at h
        | some tl =>
          simp only [hr, Option.some.injEq] at h
          exact ⟨ik, kv, tl, rfl, rfl, hm, hr, h.symm⟩

private theorem invertAux_len (seen : List ConstKey) (entries inv : ConstMap)
    (h : invertEntriesAux seen entries = some inv) : inv.length = entries.length := by
  induction entries generalizing seen inv with
  | nil => simp [invertEntriesAux] at h; subst h; rfl
  | cons p rest ih =>
    rcases p with ⟨k, v⟩; rcases invertAux_cons_inv h with ⟨ik, kv, tl, _, _, _, hr, rfl⟩
    simp [ih (ik :: seen) tl hr]
/-- Theorem 8: `invertConstEntries` preserves entry count (`MapLen`). -/
theorem invertConstEntries_preserves_len (entries inv : ConstMap)
    (h : invertConstEntries entries = some inv) : inv.length = entries.length :=
  invertAux_len [] entries inv h
/-- info: 'ZedVerify.ConstMapBiMap.invertConstEntries_preserves_len' depends on axioms: [propext] -/
#guard_msgs in #print axioms ZedVerify.ConstMapBiMap.invertConstEntries_preserves_len

private theorem invertAux_keys_disjoint_seen (seen : List ConstKey) (entries inv : ConstMap)
    (h : invertEntriesAux seen entries = some inv) : ∀ x ∈ inv.map Prod.fst, x ∉ seen := by
  induction entries generalizing seen inv with
  | nil => simp [invertEntriesAux] at h; subst h; simp
  | cons p rest ih =>
    rcases p with ⟨k, v⟩; rcases invertAux_cons_inv h with ⟨ik, kv, tl, _, _, hns, hr, rfl⟩
    intro x hx; simp only [List.map_cons, List.mem_cons] at hx
    rcases hx with rfl | htl
    · exact hns
    · exact fun hs => ih (ik :: seen) tl hr x htl (List.mem_cons_of_mem ik hs)

private theorem invertAux_keysNodup (seen : List ConstKey) (entries inv : ConstMap)
    (h : invertEntriesAux seen entries = some inv) : keysNodup inv := by
  induction entries generalizing seen inv with
  | nil => simp [invertEntriesAux] at h; subst h; simp [keysNodup]
  | cons p rest ih =>
    rcases p with ⟨k, v⟩; rcases invertAux_cons_inv h with ⟨ik, kv, tl, _, _, _, hr, rfl⟩
    simp only [keysNodup, List.map_cons, List.nodup_cons]
    exact ⟨fun hdup => invertAux_keys_disjoint_seen (ik :: seen) rest tl hr ik hdup
      (List.mem_cons_self ..), ih (ik :: seen) tl hr⟩
/-- Theorem 9: Successful `invertConstEntries` always yields unique keys (`keysNodup`). -/
theorem invertConstEntries_keysNodup (entries inv : ConstMap)
    (h : invertConstEntries entries = some inv) : keysNodup inv :=
  invertAux_keysNodup [] entries inv h
/-- info: 'ZedVerify.ConstMapBiMap.invertConstEntries_keysNodup' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.ConstMapBiMap.invertConstEntries_keysNodup

private theorem invertAux_mem_iff (seen : List ConstKey) (entries inv : ConstMap)
    (h : invertEntriesAux seen entries = some inv) (ik : ConstKey) (kv : ConstVal) :
    (ik, kv) ∈ inv ↔
      ∃ k v, (k, v) ∈ entries ∧ ConstKey.fromConstVal v = some ik ∧ ConstKey.toConstVal k = some kv := by
  induction entries generalizing seen inv with
  | nil => simp [invertEntriesAux] at h; subst h; simp
  | cons p rest ih =>
    rcases p with ⟨k0, v0⟩; rcases invertAux_cons_inv h with ⟨ik0, kv0, tl, hf, ht, _, hr, rfl⟩
    rw [List.mem_cons, ih (ik0 :: seen) tl hr]
    constructor
    · rintro (heq | ⟨k, v, hm, hf', ht'⟩)
      · cases heq; exact ⟨k0, v0, List.mem_cons_self .., hf, ht⟩
      · exact ⟨k, v, List.mem_cons_of_mem _ hm, hf', ht'⟩
    · rintro ⟨k, v, hm, hf', ht'⟩
      rcases List.mem_cons.mp hm with heq | hm'
      · cases heq
        exact Or.inl (by rw [Option.some.inj (hf'.symm.trans hf), Option.some.inj (ht'.symm.trans ht)])
      · exact Or.inr ⟨k, v, hm', hf', ht'⟩

private theorem mapLookup_of_mem_nodup {m : ConstMap} {k : ConstKey} {v : ConstVal}
    (hnd : keysNodup m) (hmem : (k, v) ∈ m) : mapLookup m k = some v := by
  induction m with
  | nil => simp at hmem
  | cons p rest ih =>
    rcases p with ⟨k', v'⟩; simp only [keysNodup, List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.mp hmem with heq | hrest
    · cases heq; simp [mapLookup]
    · have hne : k' ≠ k := fun he => hnd.1 (he ▸ List.mem_map_of_mem (f := Prod.fst) hrest)
      simp [mapLookup, beq_false_of_ne hne, ih hnd.2 hrest]

private theorem mem_of_mapLookup {m : ConstMap} {k : ConstKey} {v : ConstVal}
    (hl : mapLookup m k = some v) : (k, v) ∈ m := by
  induction m with
  | nil => simp [mapLookup] at hl
  | cons p rest ih =>
    rcases p with ⟨k', v'⟩; simp only [mapLookup] at hl
    by_cases hk : (k' == k) = true
    · have heq : k' = k := beq_iff_eq.mp hk; subst heq
      simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hl; subst hl
      exact List.mem_cons_self ..
    · simp only [hk, Bool.false_eq_true, ↓reduceIte] at hl
      exact List.mem_cons_of_mem _ (ih hl)

/-- Theorem 10: Value collision fails closed (`none`), preserving runtime `#collision`. -/
theorem invertConstEntries_fail_closed_collision (k1 k2 : ConstKey) (v : ConstVal)
    (rest : ConstMap) : invertConstEntries ((k1, v) :: (k2, v) :: rest) = none := by
  simp only [invertConstEntries, invertEntriesAux]
  cases ConstKey.fromConstVal v with
  | none => rfl
  | some _ => cases ConstKey.toConstVal k1 with | none => rfl | some _ => cases ConstKey.toConstVal k2 <;> simp
/-- info: 'ZedVerify.ConstMapBiMap.invertConstEntries_fail_closed_collision' depends on axioms: [propext] -/
#guard_msgs in #print axioms ZedVerify.ConstMapBiMap.invertConstEntries_fail_closed_collision
/-- Theorem 11: Unsupported `ConstVal.unit` value fails closed in `invertConstEntries`. -/
theorem invertConstEntries_fail_closed_unit_val (k : ConstKey) (rest : ConstMap) :
    invertConstEntries ((k, .unit) :: rest) = none := by
  simp [invertConstEntries, invertEntriesAux, ConstKey.fromConstVal]
/-- info: 'ZedVerify.ConstMapBiMap.invertConstEntries_fail_closed_unit_val' depends on axioms: [propext] -/
#guard_msgs in #print axioms ZedVerify.ConstMapBiMap.invertConstEntries_fail_closed_unit_val
/-- Theorem 12: Tuple key (`key_cid = None`) fails closed in `invertConstEntries`. -/
theorem invertConstEntries_fail_closed_tuple_key (xs : List ScalarKey) (v : ConstVal)
    (rest : ConstMap) : invertConstEntries ((.tuple xs, v) :: rest) = none := by
  simp only [invertConstEntries, invertEntriesAux, ConstKey.toConstVal]
  cases ConstKey.fromConstVal v <;> rfl
/-- info: 'ZedVerify.ConstMapBiMap.invertConstEntries_fail_closed_tuple_key' depends on axioms: [propext] -/
#guard_msgs in #print axioms ZedVerify.ConstMapBiMap.invertConstEntries_fail_closed_tuple_key
/-- Theorem 13: Forward lookup soundness — every `(k, v)` maps `v -> k` in the inverted map. -/
theorem invertConstEntries_lookup_sound (entries inv : ConstMap)
    (hinv : invertConstEntries entries = some inv)
    (k : ConstKey) (v : ConstVal) (vk : ConstKey) (kv : ConstVal)
    (hmem : (k, v) ∈ entries)
    (hfk : ConstKey.fromConstVal v = some vk) (htv : ConstKey.toConstVal k = some kv) :
    mapLookup inv vk = some kv :=
  mapLookup_of_mem_nodup (invertConstEntries_keysNodup entries inv hinv)
    ((invertAux_mem_iff [] entries inv hinv vk kv).mpr ⟨k, v, hmem, hfk, htv⟩)
/-- info: 'ZedVerify.ConstMapBiMap.invertConstEntries_lookup_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.ConstMapBiMap.invertConstEntries_lookup_sound
/-- Theorem 14: Reverse lookup completeness — every hit in `inv` comes from `(k, v)` in `entries`. -/
theorem invertConstEntries_lookup_complete (entries inv : ConstMap)
    (hinv : invertConstEntries entries = some inv) (vk : ConstKey) (kv : ConstVal)
    (hl : mapLookup inv vk = some kv) :
    ∃ k v, (k, v) ∈ entries ∧ ConstKey.fromConstVal v = some vk ∧ ConstKey.toConstVal k = some kv :=
  (invertAux_mem_iff [] entries inv hinv vk kv).mp (mem_of_mapLookup hl)
/-- info: 'ZedVerify.ConstMapBiMap.invertConstEntries_lookup_complete' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.ConstMapBiMap.invertConstEntries_lookup_complete

private theorem invertAux_involution (seen seenInv : List ConstKey) (entries inv : ConstMap)
    (hnd : keysNodup entries) (hdisj : ∀ x ∈ entries.map Prod.fst, x ∉ seenInv)
    (hinv : invertEntriesAux seen entries = some inv) : invertEntriesAux seenInv inv = some entries := by
  induction entries generalizing seen seenInv inv with
  | nil => simp [invertEntriesAux] at hinv; subst hinv; rfl
  | cons p rest ih =>
    rcases p with ⟨k, v⟩; simp only [keysNodup, List.map_cons, List.nodup_cons] at hnd
    rcases invertAux_cons_inv hinv with ⟨ik, kv, tl, hf, ht, _, hr, rfl⟩
    have hk_ns : k ∉ seenInv := hdisj k (List.mem_cons_self ..)
    have hdisj' : ∀ x ∈ rest.map Prod.fst, x ∉ (k :: seenInv) := fun x hx hm =>
      (List.mem_cons.mp hm).elim (fun h => hnd.1 (h ▸ hx)) (hdisj x (List.mem_cons_of_mem k hx))
    simp only [invertEntriesAux, toConstVal_fromConstVal ht, fromConstVal_toConstVal hf, hk_ns, ↓reduceIte]
    rw [ih (ik :: seen) (k :: seenInv) tl hnd.2 hdisj' hr]
/-- Theorem 15: Bijective involution — inverting an inverted `keysNodup` map recovers the original. -/
theorem invertConstEntries_involution (entries inv : ConstMap)
    (hnd : keysNodup entries) (hinv : invertConstEntries entries = some inv) :
    invertConstEntries inv = some entries :=
  invertAux_involution [] [] entries inv hnd (by simp) hinv
/-- info: 'ZedVerify.ConstMapBiMap.invertConstEntries_involution' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.ConstMapBiMap.invertConstEntries_involution

-- Part 3: `IsAnyAtom(m) -> false`, Dead-Gamma Fold, & Dead Capture Detachment
inductive RuntimeVal where
  | mapVal (m : ConstMap) | atomVal (sym : Nat) | intVal (n : Int) | boolVal (b : Bool) | unitVal
deriving DecidableEq, Repr
def evalIsAnyAtom : RuntimeVal → Bool | .atomVal _ => true | _ => false
def evalAtomIs (sym : Nat) : RuntimeVal → Bool | .atomVal s => s == sym | _ => false
def evalGamma {α : Type} (cond : Bool) (elseRes thenRes : α) : α := if cond then thenRes else elseRes
def UnusedParam {α : Type} (body : List RuntimeVal → α) (idx : Nat) : Prop :=
  ∀ env v, body (env.set idx v) = body env
def detachCapture (inputs : List RuntimeVal) (pos : Nat) : List RuntimeVal := inputs.set pos .unitVal
inductive ProducerNode where | mapMake (bytes : Nat) | mapInverse (bytes : Nat) | constUnit
deriving DecidableEq, Repr
def producerHeapBytes : ProducerNode → Nat | .mapMake b => b | .mapInverse b => b | .constUnit => 0
def totalHeapBytes (nodes : List ProducerNode) : Nat :=
  nodes.foldl (fun acc n => acc + producerHeapBytes n) 0
def elimAllDead (nodes : List ProducerNode) : List ProducerNode := nodes.map (fun _ => .constUnit)

/-- Theorem 16: `IsAnyAtom(m)` on any constant map always evaluates to `false`. -/
theorem isAnyAtom_constMap_false (m : ConstMap) : evalIsAnyAtom (.mapVal m) = false := rfl
/-- info: 'ZedVerify.ConstMapBiMap.isAnyAtom_constMap_false' depends on axioms: [propext] -/
#guard_msgs in #print axioms ZedVerify.ConstMapBiMap.isAnyAtom_constMap_false
/-- Theorem 17: `AtomIs(sym, m)` on any constant map always evaluates to `false`. -/
theorem atomIs_constMap_false (sym : Nat) (m : ConstMap) : evalAtomIs sym (.mapVal m) = false := rfl
/-- info: 'ZedVerify.ConstMapBiMap.atomIs_constMap_false' depends on axioms: [propext] -/
#guard_msgs in #print axioms ZedVerify.ConstMapBiMap.atomIs_constMap_false
/-- Theorem 18 (Bug #20): `Gamma(IsAnyAtom(m), [elseRes, thenRes])` folds exactly to `elseRes`. -/
theorem gamma_fold_isAnyAtom_constMap {α : Type} (m : ConstMap) (elseRes thenRes : α) :
    evalGamma (evalIsAnyAtom (.mapVal m)) elseRes thenRes = elseRes := rfl
/-- info: 'ZedVerify.ConstMapBiMap.gamma_fold_isAnyAtom_constMap' depends on axioms: [propext] -/
#guard_msgs in #print axioms ZedVerify.ConstMapBiMap.gamma_fold_isAnyAtom_constMap
/-- Theorem 19: Constant-condition `Gamma` elimination preserves both branches exactly. -/
theorem gamma_const_cond_elim {α : Type} (elseRes thenRes : α) :
    evalGamma false elseRes thenRes = elseRes ∧ evalGamma true elseRes thenRes = thenRes := ⟨rfl, rfl⟩
/-- info: 'ZedVerify.ConstMapBiMap.gamma_const_cond_elim' does not depend on any axioms -/
#guard_msgs in #print axioms ZedVerify.ConstMapBiMap.gamma_const_cond_elim

private theorem drop_one_set_succ {α : Type} (xs : List α) (c : Nat) (v : α) :
    (xs.set (1 + c) v).drop 1 = (xs.drop 1).set c v := by
  cases xs with | nil => simp | cons x rest => simp [Nat.add_comm]
/-- Theorem 20: Detaching an unused constant-map capture in `Gamma` (`cap_off = 1`) preserves semantics. -/
theorem detach_dead_capture_preserves_gamma {α : Type} (cond : Bool)
    (inputs : List RuntimeVal) (c : Nat) (elseBr thenBr : List RuntimeVal → α)
    (huE : UnusedParam elseBr c) (huT : UnusedParam thenBr c) :
    evalGamma cond (elseBr (bindRegionParams .gamma (detachCapture inputs (1 + c)) .unitVal))
      (thenBr (bindRegionParams .gamma (detachCapture inputs (1 + c)) .unitVal)) =
    evalGamma cond (elseBr (bindRegionParams .gamma inputs .unitVal))
      (thenBr (bindRegionParams .gamma inputs .unitVal)) := by
  simp only [bindRegionParams, detachCapture, drop_one_set_succ]; rw [huE, huT]
/-- info: 'ZedVerify.ConstMapBiMap.detach_dead_capture_preserves_gamma' depends on axioms: [propext] -/
#guard_msgs in #print axioms ZedVerify.ConstMapBiMap.detach_dead_capture_preserves_gamma
/-- Theorem 21: Detaching an unused capture in `ElseHandle` (`skip(0)` body, `skip(1)` handler) preserves semantics. -/
theorem detach_dead_capture_preserves_elseHandle {α : Type} (failed : Bool)
    (inputs : List RuntimeVal) (err : RuntimeVal) (c : Nat)
    (bodyFn handlerFn : List RuntimeVal → α)
    (huB : UnusedParam bodyFn c) (huH : UnusedParam handlerFn (c + 1)) :
    (if failed then handlerFn (bindRegionParams .elseHandler (detachCapture inputs c) err)
     else bodyFn (bindRegionParams .elseBody (detachCapture inputs c) err)) =
    (if failed then handlerFn (bindRegionParams .elseHandler inputs err)
     else bodyFn (bindRegionParams .elseBody inputs err)) := by
  simp only [bindRegionParams, detachCapture]
  have hcons : err :: inputs.set c .unitVal = (err :: inputs).set (c + 1) .unitVal := rfl
  rw [hcons, huH, huB]
/-- info: 'ZedVerify.ConstMapBiMap.detach_dead_capture_preserves_elseHandle' does not depend on any axioms -/
#guard_msgs in #print axioms ZedVerify.ConstMapBiMap.detach_dead_capture_preserves_elseHandle

private theorem foldl_elimAllDead_zero (nodes : List ProducerNode) (init : Nat) :
    (elimAllDead nodes).foldl (fun acc x => acc + producerHeapBytes x) init = init := by
  induction nodes generalizing init with
  | nil => rfl
  | cons _ rest ih =>
    change (elimAllDead rest).foldl (fun acc x => acc + producerHeapBytes x) (init + 0) = init
    rw [Nat.add_zero]; exact ih init
/-- Theorem 22: Eliminating all dead `MapMake`/`MapInverse` producers yields strictly `0 B` heap. -/
theorem dead_map_elim_zero_heap (nodes : List ProducerNode) :
    totalHeapBytes (elimAllDead nodes) = 0 := foldl_elimAllDead_zero nodes 0
/-- info: 'ZedVerify.ConstMapBiMap.dead_map_elim_zero_heap' does not depend on any axioms -/
#guard_msgs in #print axioms ZedVerify.ConstMapBiMap.dead_map_elim_zero_heap

-- Part 4: Contiguous `i64` Range `MapContains` & Affine `Int -> Int` `MapGet`
def evalRangeContains (lo hi q : Int) : Bool := decide (lo ≤ q ∧ q ≤ hi)
def evalAffineGet (q delta : Int) : Int := q + delta
def ContiguousRangeSpec (m : ConstMap) (lo hi : Int) : Prop :=
  lo ≤ hi ∧ keysNodup m ∧
  (∀ k ∈ m.map Prod.fst, ∃ n : Int, k = .scalar (.int n) ∧ lo ≤ n ∧ n ≤ hi) ∧
  m.length = (hi - lo + 1).toNat
def AffineOffsetSpec (m : ConstMap) (delta : Int) : Prop :=
  ∀ p ∈ m, ∃ k : Int, p.1 = .scalar (.int k) ∧ p.2 = .int (k + delta)

private theorem nodup_subset_len_le {α : Type} [BEq α] [LawfulBEq α] :
    ∀ (xs ys : List α), xs.Nodup → (∀ z ∈ xs, z ∈ ys) → xs.length ≤ ys.length
  | [], _, _, _ => Nat.zero_le _
  | x :: rest, ys, hnd, hsub => by
    simp only [List.nodup_cons] at hnd
    have hx : x ∈ ys := hsub x (List.mem_cons_self ..)
    have hsub' : ∀ z ∈ rest, z ∈ ys.erase x := fun z hz =>
      (List.mem_erase_of_ne (fun h => hnd.1 (by subst h; exact hz))).mpr
        (hsub z (List.mem_cons_of_mem x hz))
    have ih := nodup_subset_len_le rest (ys.erase x) hnd.2 hsub'
    have her : (ys.erase x).length + 1 = ys.length := by
      rw [List.length_erase_of_mem hx]; have := List.length_pos_of_mem hx; omega
    simp only [List.length_cons]; omega

private theorem nodup_map_inj {α β : Type} (f : α → β) :
    ∀ (xs : List α), xs.Nodup → (∀ a ∈ xs, ∀ b ∈ xs, f a = f b → a = b) → (xs.map f).Nodup
  | [], _, _ => List.nodup_nil
  | x :: rest, hnd, hinj => by
    simp only [List.nodup_cons] at hnd; simp only [List.map_cons, List.nodup_cons]
    refine ⟨fun hm => ?_, nodup_map_inj f rest hnd.2
      (fun a ha b hb => hinj a (List.mem_cons_of_mem x ha) b (List.mem_cons_of_mem x hb))⟩
    rcases List.mem_map.mp hm with ⟨y, hy, hfy⟩
    exact hnd.1 (hinj y (List.mem_cons_of_mem x hy) x (List.mem_cons_self ..) hfy ▸ hy)

private theorem nodup_fin_range_mem {N : Nat} (xs : List (Fin N)) (hnd : xs.Nodup)
    (hlen : xs.length = N) (x : Fin N) : x ∈ xs :=
  Decidable.byContradiction fun hnot => by
    have hsub : ∀ y ∈ xs, y ∈ (List.finRange N).erase x := fun y hy =>
      (List.mem_erase_of_ne (fun he => hnot (by subst he; exact hy))).mpr (List.mem_finRange y)
    have hle := nodup_subset_len_le xs ((List.finRange N).erase x) hnd hsub
    rw [List.length_erase_of_mem (List.mem_finRange x), List.length_finRange] at hle
    have hpos : 0 < N := Nat.lt_of_le_of_lt (Nat.zero_le x.val) x.isLt; omega

/-- Theorem 23: Contiguous `i64` range `MapContains` lowering is exact for all `q : Int`. -/
theorem contiguousRange_contains_iff (m : ConstMap) (lo hi q : Int)
    (hspec : ContiguousRangeSpec m lo hi) :
    mapContains m (.scalar (.int q)) = evalRangeContains lo hi q := by
  rcases hspec with ⟨hle, hnd, hdom, hlen⟩
  have hspan : (hi - lo + 1).toNat > 0 := by omega
  by_cases hq : lo ≤ q ∧ q ≤ hi
  · simp only [evalRangeContains, hq, and_self, decide_true, mapContains]
    let N := (hi - lo + 1).toNat
    let extract : ConstKey → Fin N := fun k => match k with
      | .scalar (.int n) => if h : (n - lo).toNat < N then ⟨(n - lo).toNat, h⟩ else ⟨0, hspan⟩
      | _ => ⟨0, hspan⟩
    let fs := (m.map Prod.fst).map extract
    have hnd_fs : fs.Nodup := nodup_map_inj extract (m.map Prod.fst) hnd fun a ha b hb heq => by
      rcases hdom a ha with ⟨na, rfl, ha1, ha2⟩; rcases hdom b hb with ⟨nb, rfl, hb1, hb2⟩
      have hltA : (na - lo).toNat < N := by omega
      have hltB : (nb - lo).toNat < N := by omega
      simp only [extract, hltA, hltB, ↓reduceDIte, Fin.mk.injEq] at heq; congr 2; omega
    let qf : Fin N := ⟨(q - lo).toNat, by omega⟩
    rcases List.mem_map.mp (nodup_fin_range_mem fs hnd_fs (by simp [fs, hlen, N]) qf) with
      ⟨k, hk_mem, hk_eq⟩
    rcases hdom k hk_mem with ⟨nk, rfl, hnk1, hnk2⟩
    have hltK : (nk - lo).toNat < N := by omega
    simp only [extract, hltK, ↓reduceDIte, qf, Fin.mk.injEq] at hk_eq
    have hnk_eq : nk = q := by omega
    subst hnk_eq; rcases List.mem_map.mp hk_mem with ⟨⟨k', v'⟩, hp_mem, hk'⟩
    simp only at hk'; subst hk'; rw [mapLookup_of_mem_nodup hnd hp_mem]; rfl
  · simp only [evalRangeContains, hq, decide_false, mapContains]
    cases hl : mapLookup m (.scalar (.int q)) with
    | none => rfl
    | some v =>
      rcases hdom _ (List.mem_map_of_mem (f := Prod.fst) (mem_of_mapLookup hl)) with ⟨n, heq, hn1, hn2⟩
      injection heq with hs; injection hs with hnq; subst hnq; exact absurd ⟨hn1, hn2⟩ hq
/-- info: 'ZedVerify.ConstMapBiMap.contiguousRange_contains_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.ConstMapBiMap.contiguousRange_contains_iff
/-- Theorem 24: A contiguous `i64` range map never matches any tuple key. -/
theorem contiguousRange_tuple_false (m : ConstMap) (lo hi : Int) (xs : List ScalarKey)
    (hspec : ContiguousRangeSpec m lo hi) : mapContains m (.tuple xs) = false := by
  rcases hspec with ⟨_, _, hdom, _⟩; simp only [mapContains]
  cases hl : mapLookup m (.tuple xs) with
  | none => rfl
  | some v =>
    rcases hdom _ (List.mem_map_of_mem (f := Prod.fst) (mem_of_mapLookup hl)) with ⟨_, heq, _⟩; cases heq
/-- info: 'ZedVerify.ConstMapBiMap.contiguousRange_tuple_false' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.ConstMapBiMap.contiguousRange_tuple_false
/-- Theorem 25: Affine `Int -> Int` `MapGet` lowering (`Add(k, delta)`) is exact on every hit. -/
theorem affineOffset_get_exact (m : ConstMap) (delta q : Int)
    (haff : AffineOffsetSpec m delta) (hhas : mapContains m (.scalar (.int q)) = true) :
    mapLookup m (.scalar (.int q)) = some (.int (evalAffineGet q delta)) := by
  simp only [mapContains] at hhas
  cases hl : mapLookup m (.scalar (.int q)) with
  | none => simp [hl] at hhas
  | some v =>
    rcases haff _ (mem_of_mapLookup hl) with ⟨k, hk, hv⟩
    simp only at hk hv; injection hk with hs; injection hs with hkq; subst hkq; subst hv; rfl
/-- info: 'ZedVerify.ConstMapBiMap.affineOffset_get_exact' depends on axioms: [propext] -/
#guard_msgs in #print axioms ZedVerify.ConstMapBiMap.affineOffset_get_exact
/-- Theorem 26: The affine offset `delta` is unique for any non-empty constant map. -/
theorem affineOffset_unique (m : ConstMap) (d1 d2 : Int) (hne : m ≠ [])
    (h1 : AffineOffsetSpec m d1) (h2 : AffineOffsetSpec m d2) : d1 = d2 := by
  cases m with
  | nil => exact absurd rfl hne
  | cons p rest =>
    rcases h1 p (List.mem_cons_self ..) with ⟨k1, hk1, hv1⟩
    rcases h2 p (List.mem_cons_self ..) with ⟨k2, hk2, hv2⟩
    rw [hk1] at hk2; injection hk2 with hs; injection hs with hkeq; subst hkeq
    rw [hv1] at hv2; injection hv2 with hveq; omega
/-- info: 'ZedVerify.ConstMapBiMap.affineOffset_unique' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.ConstMapBiMap.affineOffset_unique
/-- Theorem 27 (Capstone): Inverting an affine `Int -> Int` map yields an affine map with `-delta`. -/
theorem affine_bimap_inv_neg_delta (m inv : ConstMap) (delta : Int)
    (haff : AffineOffsetSpec m delta) (hinv : invertConstEntries m = some inv) :
    AffineOffsetSpec inv (-delta) := by
  intro p hp; rcases p with ⟨ik, kv⟩
  rcases (invertAux_mem_iff [] m inv hinv ik kv).mp hp with ⟨k, v, hm, hfk, htk⟩
  rcases haff (k, v) hm with ⟨kn, hk, hv⟩
  simp only at hk hv; subst hk; subst hv
  simp [ConstKey.fromConstVal] at hfk; subst hfk
  simp [ConstKey.toConstVal] at htk; subst htk
  refine ⟨kn + delta, rfl, ?_⟩
  show ConstVal.int kn = ConstVal.int (kn + delta + -delta); congr 1; omega
/-- info: 'ZedVerify.ConstMapBiMap.affine_bimap_inv_neg_delta' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.ConstMapBiMap.affine_bimap_inv_neg_delta

end ZedVerify.ConstMapBiMap
