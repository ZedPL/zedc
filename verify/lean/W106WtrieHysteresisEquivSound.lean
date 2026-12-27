/-!
# Flat-Array vs. 8-Way Persistent `wtrie` Semantic Equivalence Under COW Demotion Hysteresis
Standalone zero-trust Lean 4 formalization (zero `import`, `sorry`, `admit`, `axiom`,
`native_decide`, `unsafe`, `partial`, warnings) of Zed's dual flat-array / 8-way persistent
`wtrie` representation and delayed COW demotion hysteresis (`rt_shim.c`: `S1_WLEAF_BITS = 7`,
`S1_WLEAF_N = 128`, `S1_ARR_COW_HYST_MAX_LEN = 8192`, `S1_ARR_COW_HYST_STRIKES = 3`,
`s1_arr_cow_should_promote`, `s1_arr_cow_record_strike`, `s1_arr_flat_to_wtrie`).
-/
namespace W106WtrieHysteresisEquivSound
/-! ## 1. Runtime Constants & Delayed COW Hysteresis Parameters -/
def WLEAF_BITS : Nat := 7            -- S1_WLEAF_BITS = 7u
def WLEAF_N : Nat := 128             -- S1_WLEAF_N = 1 << 7 (128 scalar int64s per wide leaf)
def WINNER_N : Nat := 8              -- S1_WINNER_N = 8 (2^3 children per inner node)
def COW_PROMOTE_MIN_LEN : Nat := 512 -- flat arrays <= 512 never promote to wtrie
def COW_HYST_MAX_LEN : Nat := 8192   -- S1_ARR_COW_HYST_MAX_LEN = 8192LL
def COW_HYST_STRIKES : Nat := 3      -- S1_ARR_COW_HYST_STRIKES = 3u
theorem wleaf_n_eq_pow : WLEAF_N = 2 ^ WLEAF_BITS := rfl
def subCap (steps : Nat) : Nat := WLEAF_N * WINNER_N ^ steps
theorem subCap_zero : subCap 0 = WLEAF_N := by simp [subCap]
theorem subCap_succ (s : Nat) : subCap (s + 1) = subCap s * WINNER_N := by
  simp [subCap, Nat.pow_succ, Nat.mul_assoc]
theorem subCap_pos (s : Nat) : 0 < subCap s := by
  unfold subCap WLEAF_N WINNER_N; exact Nat.mul_pos (by decide) (Nat.pow_pos (by decide))
def cowProbation (len : Nat) : Nat :=
  if len / 32 < 16 then 16 else if len / 32 > 256 then 256 else len / 32
theorem cowProbation_bounds (len : Nat) : 16 ≤ cowProbation len ∧ cowProbation len ≤ 256 := by
  unfold cowProbation; split
  · omega
  · split <;> omega
def initFlattenCd (len : Nat) : Nat := cowProbation len
def cowStrikeLimit (len : Nat) (elemRc : Bool) : Nat := if !elemRc && len ≤ COW_HYST_MAX_LEN then COW_HYST_STRIKES else 1
def cowShouldPromote (len : Nat) (sc : Bool) (strikes : Nat) (elemRc : Bool) : Bool :=
  if len ≤ COW_PROMOTE_MIN_LEN || !sc then false else decide (strikes ≥ cowStrikeLimit len elemRc)
def recordStrike (prev : Nat) : Nat := if prev < 15 then prev + 1 else 15
def decaySharedCow (sc : Bool) (prob : Nat) : Bool × Nat :=
  if sc then if prob ≥ 2 then (true, prob - 1) else (false, 0) else (false, 0)
def decaySharedCowN : Nat → Bool → Nat → Bool × Nat
  | 0, sc, prob => (sc, prob)
  | k + 1, sc, prob => let p := decaySharedCow sc prob; decaySharedCowN k p.1 p.2
theorem decaySharedCowN_clears (prob : Nat) (h : 0 < prob) :
    decaySharedCowN prob true prob = (false, 0) := by
  induction prob with
  | zero => contradiction
  | succ n ih => cases n with
    | zero => rfl
    | succ m =>
        have hs : decaySharedCow true (m + 2) = (true, m + 1) := by simp [decaySharedCow]
        rw [decaySharedCowN, hs]; exact ih (Nat.succ_pos m)
/-! ## 2. Chunking & 8-Way Persistent Wide-Trie (`WNode`) -/
def chunksOfAux (k : Nat) : Nat → List Int → List (List Int)
  | 0, _ => [] | _, [] => []
  | fuel + 1, xs => if k = 0 then [xs] else xs.take k :: chunksOfAux k fuel (xs.drop k)
def chunksOf (k : Nat) (xs : List Int) : List (List Int) := chunksOfAux k xs.length xs
private theorem chunksOfAux_spec (k fuel : Nat) (hk : 0 < k) (xs : List Int) (hf : xs.length ≤ fuel) :
    (chunksOfAux k fuel xs).flatten = xs ∧
    (∀ n, xs.length ≤ k * n → (chunksOfAux k fuel xs).length ≤ n) ∧
    (∀ c ∈ chunksOfAux k fuel xs, c.length ≤ k) ∧
    (∀ j, (hj : j + 1 < (chunksOfAux k fuel xs).length) → (chunksOfAux k fuel xs)[j].length = k) := by
  induction fuel generalizing xs with
  | zero => cases xs with
    | nil => exact ⟨rfl, fun _ _ => by simp [chunksOfAux], by simp [chunksOfAux],
                    fun _ hj => by simp [chunksOfAux] at hj⟩
    | cons _ _ => simp at hf
  | succ f ih => cases xs with
    | nil => exact ⟨rfl, fun _ _ => by simp [chunksOfAux], by simp [chunksOfAux],
                    fun _ hj => by simp [chunksOfAux] at hj⟩
    | cons a tl =>
        have hne : k ≠ 0 := Nat.ne_of_gt hk
        rcases ih _ (by simp at hf ⊢; omega : ((a :: tl).drop k).length ≤ f) with
          ⟨hfl, hlen, hcle, hnl⟩
        simp only [chunksOfAux, hne, ↓reduceIte]
        refine ⟨by rw [List.flatten_cons, hfl, List.take_append_drop], ?_, ?_, ?_⟩
        · intro n hn; cases n with
          | zero => simp at hn
          | succ m =>
              simp only [List.length_cons]
              exact Nat.succ_le_succ (hlen m (by
                simp only [List.length_drop, List.length_cons, Nat.mul_succ] at hn ⊢; omega))
        · intro c hc; rcases List.mem_cons.mp hc with rfl | hm
          · exact List.length_take_le k (a :: tl)
          · exact hcle c hm
        · intro j hj; cases j with
          | zero =>
              have hne_t : chunksOfAux k f ((a :: tl).drop k) ≠ [] := fun he => by simp [he] at hj
              have hgt : k ≤ (a :: tl).length := by
                rcases Nat.lt_or_ge (a :: tl).length k with hlt | hge
                · have hdn : (a :: tl).drop k = [] := List.drop_eq_nil_of_le (Nat.le_of_lt hlt)
                  cases f with
                  | zero => exact False.elim (hne_t rfl)
                  | succ _ => simp [chunksOfAux, hdn] at hne_t
                · exact hge
              simp only [List.getElem_cons_zero, List.length_take, List.length_cons] at hgt ⊢; omega
          | succ j' => exact hnl j' (by simp at hj; omega)
inductive WNode where
  | leaf (elems : List Int)
  | inner (children : List WNode)
mutual
  def WNode.toList : WNode → List Int
    | .leaf elems => elems | .inner cs => WNode.toListList cs
  def WNode.toListList : List WNode → List Int
    | [] => [] | c :: rest => c.toList ++ WNode.toListList rest
end
private theorem toListList_eq_flatMap (cs : List WNode) :
    WNode.toListList cs = (cs.map WNode.toList).flatten := by
  induction cs with | nil => rfl | cons c rest ih => simp [WNode.toListList, ih]
def WNodeWf : Nat → WNode → Prop
  | 0, .leaf elems => elems.length ≤ WLEAF_N
  | steps + 1, .inner cs =>
      cs.length ≤ WINNER_N ∧
      (∀ j, (hj : j < cs.length) → WNodeWf steps cs[j]) ∧
      (∀ j, (hj : j + 1 < cs.length) → cs[j].toList.length = subCap steps)
  | _, _ => False
def WNode.at : Nat → WNode → Nat → Option Int
  | 0, .leaf elems, idx => elems[idx]?
  | steps + 1, .inner cs, idx =>
      match cs[idx / subCap steps]? with
      | some child => child.at steps (idx % subCap steps) | none => none
  | _, _, _ => none
def WNode.set : Nat → WNode → Nat → Int → WNode
  | 0, .leaf elems, idx, val => .leaf (elems.set idx val)
  | steps + 1, .inner cs, idx, val =>
      let cap := subCap steps
      match cs[idx / cap]? with
      | some child => .inner (cs.set (idx / cap) (child.set steps (idx % cap) val))
      | none => .inner cs
  | _, n, _, _ => n
private theorem getElem?_some_lt {α : Type} {xs : List α} {i : Nat} {x : α} (h : xs[i]? = some x) :
    i < xs.length := by
  rcases Nat.lt_or_ge i xs.length with hlt | hge
  · exact hlt
  · rw [List.getElem?_eq_none hge] at h; contradiction
private theorem list_set_append_left {α : Type} (xs ys : List α) (i : Nat) (v : α)
    (hi : i < xs.length) : (xs ++ ys).set i v = xs.set i v ++ ys := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons a tl ih => cases i with
    | zero => rfl | succ j => exact congrArg (a :: ·) (ih j (by simp at hi; omega))
private theorem list_set_append_right {α : Type} (xs ys : List α) (i : Nat) (v : α)
    (hi : xs.length ≤ i) : (xs ++ ys).set i v = xs ++ ys.set (i - xs.length) v := by
  induction xs generalizing i with
  | nil => simp
  | cons a tl ih => cases i with
    | zero => simp at hi
    | succ j =>
        simp only [List.cons_append, List.set_cons_succ, List.length_cons, Nat.succ_sub_succ_eq_sub]
        exact congrArg (a :: ·) (ih j (by simp at hi; omega))
private theorem flatten_getElem?_chunks (cap : Nat) (hcap : 0 < cap) :
    ∀ (xss : List (List Int)),
      (∀ j, (hj : j < xss.length) → xss[j].length ≤ cap) →
      (∀ j, (hj : j + 1 < xss.length) → xss[j].length = cap) →
      ∀ idx, xss.flatten[idx]? =
        match xss[idx / cap]? with | some xs => xs[idx % cap]? | none => none
  | [], _, _, _ => by simp
  | xs :: rest, hle, hfull, idx => by
      have hxs_le : xs.length ≤ cap := hle 0 (by simp)
      by_cases hlt : idx < cap
      · simp only [Nat.div_eq_of_lt hlt, Nat.mod_eq_of_lt hlt,
          List.getElem?_cons_zero, List.flatten_cons]
        cases rest with
        | nil => simp
        | cons y ys => have h := hfull 0 (by simp); rw [List.getElem?_append_left (by simp at h; omega)]
      · have hge : cap ≤ idx := Nat.le_of_not_gt hlt
        have hq : idx / cap = (idx - cap) / cap + 1 := by have := Nat.div_eq_sub_div hcap hge; omega
        cases rest with
        | nil =>
            simp only [List.flatten_cons, List.flatten_nil, List.append_nil,
              hq, List.getElem?_cons_succ, List.getElem?_nil]
            exact List.getElem?_eq_none (Nat.le_trans hxs_le hge)
        | cons y ys =>
            have hxs_eq : xs.length = cap := hfull 0 (by simp)
            simp only [List.flatten_cons, hq, Nat.mod_eq_sub_mod hge, List.getElem?_cons_succ]
            rw [List.getElem?_append_right (by omega), hxs_eq]
            exact flatten_getElem?_chunks cap hcap (y :: ys)
              (fun j hj => hle (j + 1) (by simp at hj ⊢; omega))
              (fun j hj => hfull (j + 1) (by simp at hj ⊢; omega)) (idx - cap)
private theorem flatten_length_le_chunks (cap : Nat) :
    ∀ (xss : List (List Int)),
      (∀ j, (hj : j < xss.length) → xss[j].length ≤ cap) → xss.flatten.length ≤ cap * xss.length
  | [], _ => by simp
  | xs :: rest, hle => by
      have h0 : xs.length ≤ cap := hle 0 (by simp)
      have hr := flatten_length_le_chunks cap rest (fun j hj => hle (j + 1) (by simp at hj ⊢; omega))
      simp only [List.flatten_cons, List.length_append, List.length_cons, Nat.mul_succ]; omega
theorem WNodeWf_len_le {steps : Nat} {n : WNode} (hwf : WNodeWf steps n) :
    n.toList.length ≤ subCap steps := by
  induction steps generalizing n with
  | zero => cases n with
    | leaf _ => simpa [WNodeWf, WNode.toList, subCap_zero] using hwf | inner _ => simp [WNodeWf] at hwf
  | succ s ih => cases n with
    | leaf _ => simp [WNodeWf] at hwf
    | inner cs =>
        rcases hwf with ⟨hlen, hchild, _⟩
        rw [WNode.toList, toListList_eq_flatMap, subCap_succ]
        have hf := flatten_length_le_chunks (subCap s) (cs.map WNode.toList) (fun j hj => by
          simp only [List.length_map] at hj; simp only [List.getElem_map]; exact ih (hchild j hj))
        simp only [List.length_map] at hf; exact Nat.le_trans hf (Nat.mul_le_mul_left (subCap s) hlen)
theorem WNode.at_eq_toList {steps : Nat} {n : WNode} (hwf : WNodeWf steps n) (idx : Nat) :
    n.at steps idx = n.toList[idx]? := by
  induction steps generalizing n idx with
  | zero => cases n with | leaf _ => rfl | inner _ => simp [WNodeWf] at hwf
  | succ s ih => cases n with
    | leaf _ => simp [WNodeWf] at hwf
    | inner cs =>
        rcases hwf with ⟨_, hchild, hfull⟩
        rw [WNode.toList, toListList_eq_flatMap, flatten_getElem?_chunks (subCap s) (subCap_pos s) _
          (fun j hj => by simp only [List.length_map] at hj; simp only [List.getElem_map]
                          exact WNodeWf_len_le (hchild j hj))
          (fun j hj => by simp only [List.length_map] at hj; simp only [List.getElem_map]
                          exact hfull j hj) idx]
        simp only [WNode.at, List.getElem?_map]
        cases hget : cs[idx / subCap s]? with
        | none => rfl
        | some child =>
            have hlt := getElem?_some_lt hget
            have heq : cs[idx / subCap s] = child := by
              rw [List.getElem?_eq_getElem hlt] at hget; exact Option.some.inj hget
            rw [← heq]; exact ih (hchild _ hlt) (idx % subCap s)
private theorem flatten_set_chunks (cap : Nat) (hcap : 0 < cap) :
    ∀ (xss : List (List Int)),
      (∀ j, (hj : j < xss.length) → xss[j].length ≤ cap) →
      (∀ j, (hj : j + 1 < xss.length) → xss[j].length = cap) →
      ∀ idx val,
        (match xss[idx / cap]? with
         | some xs => xss.set (idx / cap) (xs.set (idx % cap) val)
         | none => xss).flatten = xss.flatten.set idx val
  | [], _, _, _, _ => by simp
  | xs :: rest, hle, hfull, idx, val => by
      have hxs_le : xs.length ≤ cap := hle 0 (by simp)
      by_cases hlt : idx < cap
      · simp only [Nat.div_eq_of_lt hlt, Nat.mod_eq_of_lt hlt,
          List.getElem?_cons_zero, List.set_cons_zero, List.flatten_cons]
        cases rest with
        | nil => simp
        | cons y ys =>
            have hxs_eq : xs.length = cap := hfull 0 (by simp)
            exact (list_set_append_left xs (y :: ys).flatten idx val (by omega)).symm
      · have hge : cap ≤ idx := Nat.le_of_not_gt hlt
        have hq : idx / cap = (idx - cap) / cap + 1 := by have := Nat.div_eq_sub_div hcap hge; omega
        cases rest with
        | nil =>
            simp only [hq, List.getElem?_cons_succ, List.getElem?_nil,
              List.flatten_cons, List.flatten_nil, List.append_nil]
            exact (List.set_eq_of_length_le (Nat.le_trans hxs_le hge)).symm
        | cons y ys =>
            have hxs_eq : xs.length = cap := hfull 0 (by simp)
            have ih := flatten_set_chunks cap hcap (y :: ys)
              (fun j hj => hle (j + 1) (by simp at hj ⊢; omega))
              (fun j hj => hfull (j + 1) (by simp at hj ⊢; omega)) (idx - cap) val
            simp only [hq, Nat.mod_eq_sub_mod hge, List.getElem?_cons_succ, List.flatten_cons]
            rw [list_set_append_right xs (y ++ ys.flatten) idx val (by omega), hxs_eq]
            change _ = xs ++ (y :: ys).flatten.set (idx - cap) val
            rw [← ih]; cases (y :: ys)[(idx - cap) / cap]? <;> simp
theorem WNode.set_wf_and_toList {steps : Nat} {n : WNode} (hwf : WNodeWf steps n)
    (idx : Nat) (val : Int) :
    WNodeWf steps (n.set steps idx val) ∧ (n.set steps idx val).toList = n.toList.set idx val := by
  induction steps generalizing n idx with
  | zero => cases n with
    | leaf _ => exact ⟨by simpa [WNodeWf, WNode.set, List.length_set] using hwf, rfl⟩
    | inner _ => simp [WNodeWf] at hwf
  | succ s ih => cases n with
    | leaf _ => simp [WNodeWf] at hwf
    | inner cs =>
        rcases hwf with ⟨hlen, hchild, hfull⟩
        have hflat := flatten_set_chunks (subCap s) (subCap_pos s) (cs.map WNode.toList)
          (fun j hj => by simp only [List.length_map] at hj; simp only [List.getElem_map]
                          exact WNodeWf_len_le (hchild j hj))
          (fun j hj => by simp only [List.length_map] at hj; simp only [List.getElem_map]
                          exact hfull j hj) idx val
        simp only [WNode.set]
        cases hget : cs[idx / subCap s]? with
        | none =>
            simp only [List.getElem?_map, hget, Option.map_none] at hflat
            exact ⟨⟨hlen, hchild, hfull⟩, by rw [WNode.toList, toListList_eq_flatMap]; exact hflat⟩
        | some child =>
            have hlt := getElem?_some_lt hget
            have heq : cs[idx / subCap s] = child := by
              rw [List.getElem?_eq_getElem hlt] at hget; exact Option.some.inj hget
            have hsub := ih (heq ▸ hchild _ hlt) (idx % subCap s)
            refine ⟨⟨by simpa [List.length_set] using hlen, ?_, ?_⟩, ?_⟩
            · intro j hj; simp only [List.length_set] at hj; by_cases hjeq : j = idx / subCap s
              · subst hjeq; simpa [List.getElem_set_self] using hsub.1
              · rw [List.getElem_set_ne (Ne.symm hjeq)]; exact hchild j hj
            · intro j hj; simp only [List.length_set] at hj; by_cases hjeq : j = idx / subCap s
              · subst hjeq; simp only [List.getElem_set_self, hsub.2, List.length_set]
                rw [← heq]; exact hfull _ hj
              · rw [List.getElem_set_ne (Ne.symm hjeq)]; exact hfull j hj
            · rw [WNode.toList, WNode.toList, toListList_eq_flatMap, toListList_eq_flatMap,
                  List.map_set, hsub.2]
              simp only [List.getElem?_map, hget, Option.map_some] at hflat; exact hflat
def buildNode : Nat → List Int → WNode
  | 0, xs => .leaf xs | steps + 1, xs => .inner ((chunksOf (subCap steps) xs).map (buildNode steps))
theorem buildNode_wf_and_toList (steps : Nat) (xs : List Int) (hlen : xs.length ≤ subCap steps) :
    WNodeWf steps (buildNode steps xs) ∧ (buildNode steps xs).toList = xs := by
  induction steps generalizing xs with
  | zero => exact ⟨by simpa [WNodeWf, buildNode, subCap_zero] using hlen, rfl⟩
  | succ s ih =>
      rcases chunksOfAux_spec (subCap s) xs.length (subCap_pos s) xs (Nat.le_refl _) with
        ⟨hfl, hlenC, hcle, hnl⟩
      let chunks := chunksOf (subCap s) xs
      have hch_le : ∀ j, (hj : j < chunks.length) → chunks[j].length ≤ subCap s :=
        fun j hj => hcle _ (List.getElem_mem hj)
      have hmap : (chunks.map (buildNode s)).map WNode.toList = chunks := by
        apply List.ext_getElem (by simp)
        intro j _ hj2; simp only [List.getElem_map]; exact (ih chunks[j] (hch_le j hj2)).2
      refine ⟨⟨by rw [subCap_succ] at hlen; simpa [chunks, chunksOf] using hlenC WINNER_N hlen,
               ?_, ?_⟩, ?_⟩
      · intro j hj; simp only [List.length_map] at hj; simp only [List.getElem_map]
        exact (ih chunks[j] (hch_le j hj)).1
      · intro j hj; simp only [List.length_map] at hj; simp only [List.getElem_map]
        rw [(ih chunks[j] (hch_le j (Nat.lt_of_succ_lt hj))).2]; exact hnl j hj
      · rw [buildNode, WNode.toList, toListList_eq_flatMap]
        change ((chunks.map (buildNode s)).map WNode.toList).flatten = xs; rw [hmap]; exact hfl
def stepsForLenAux (len : Nat) : Nat → Nat → Nat
  | 0, s => s | fuel + 1, s => if len ≤ subCap s then s else stepsForLenAux len fuel (s + 1)
def stepsForLen (len : Nat) : Nat := stepsForLenAux len len 0
private theorem subCap_ge_linear (s : Nat) : s + 1 ≤ subCap s := by
  induction s with | zero => decide | succ k ih => rw [subCap_succ]; unfold WINNER_N; omega
private theorem stepsForLenAux_le (len fuel s : Nat) (h : len ≤ s + fuel + 1) :
    len ≤ subCap (stepsForLenAux len fuel s) := by
  induction fuel generalizing s with
  | zero => exact Nat.le_trans h (subCap_ge_linear s)
  | succ f ih => simp only [stepsForLenAux]; split
                 · assumption
                 · exact ih (s + 1) (by omega)
theorem len_le_subCap_stepsForLen (len : Nat) : len ≤ subCap (stepsForLen len) :=
  stepsForLenAux_le len len 0 (by omega)
/-! ## 3. Dual Flat / 8-Way `wtrie` State Machine Under COW Hysteresis -/
inductive ArrRep where
  | flat (data : List Int) (sharedCow : Bool) (probation : Nat) (strikes : Nat)
  | wtrie (len : Nat) (steps : Nat) (root : WNode) (flattenCd : Nat)
def ArrRep.model : ArrRep → List Int
  | .flat data _ _ _ => data | .wtrie _ _ root _ => root.toList
def ArrRep.wf : ArrRep → Prop
  | .flat _ _ _ _ => True | .wtrie len steps root _ => WNodeWf steps root ∧ root.toList.length = len
def ArrRep.len : ArrRep → Nat
  | .flat data _ _ _ => data.length | .wtrie len _ _ _ => len
def ArrRep.at : ArrRep → Nat → Option Int
  | .flat data _ _ _, idx => data[idx]? | .wtrie _ steps root _, idx => root.at steps idx
def ArrRep.isFlat : ArrRep → Bool
  | .flat _ _ _ _ => true | .wtrie _ _ _ _ => false
def flatToWtrie (data : List Int) : ArrRep :=
  let s := stepsForLen data.length; .wtrie data.length s (buildNode s data) (initFlattenCd data.length)
def wtrieToFlat (root : WNode) : ArrRep := .flat root.toList false 0 0
theorem flatToWtrie_wf (data : List Int) : (flatToWtrie data).wf := by
  have h := buildNode_wf_and_toList (stepsForLen data.length) data (len_le_subCap_stepsForLen data.length)
  exact ⟨h.1, by rw [h.2]⟩
theorem flatToWtrie_model (data : List Int) : (flatToWtrie data).model = data :=
  (buildNode_wf_and_toList (stepsForLen data.length) data (len_le_subCap_stepsForLen data.length)).2
def ArrRep.set (r : ArrRep) (rc idx : Nat) (val : Int) (elemRc : Bool := false) : ArrRep :=
  match r with
  | .flat data sc prob strikes =>
      if idx ≥ data.length then .flat data sc prob strikes
      else if data[idx]? = some val then
        if rc = 1 then let p := decaySharedCow sc prob; .flat data p.1 p.2 (if p.1 then strikes else 0)
        else .flat data sc prob strikes
      else if rc = 1 then let p := decaySharedCow sc prob; .flat (data.set idx val) p.1 p.2 (if p.1 then strikes else 0)
      else if cowShouldPromote data.length sc strikes elemRc then
        let s := stepsForLen data.length
        .wtrie data.length s ((buildNode s data).set s idx val) (initFlattenCd data.length)
      else let big := data.length > COW_PROMOTE_MIN_LEN
        .flat (data.set idx val) (decide big) (if big then cowProbation data.length else 0)
          (if big then recordStrike (if sc then strikes else 0) else 0)
  | .wtrie len steps root cd =>
      if idx ≥ len then .wtrie len steps root cd
      else if rc = 1 ∧ cd = 0 then .flat (root.toList.set idx val) false 0 0
      else .wtrie len steps (root.set steps idx val) (if rc = 1 then cd - 1 else initFlattenCd len)
/-! ## 4. Semantic Equivalence, Trace Refinement & Hysteresis Modes -/
theorem ArrRep.len_eq_model {r : ArrRep} (hwf : r.wf) : r.len = r.model.length := by
  cases r with | flat _ _ _ _ => rfl | wtrie _ _ _ _ => exact hwf.2.symm
theorem ArrRep.at_eq_model {r : ArrRep} (hwf : r.wf) (idx : Nat) : r.at idx = r.model[idx]? := by
  cases r with | flat _ _ _ _ => rfl | wtrie _ _ _ _ => exact WNode.at_eq_toList hwf.1 idx
private theorem list_set_eq_self_of_getElem? {xs : List Int} {idx : Nat} {val : Int}
    (h : xs[idx]? = some val) : xs.set idx val = xs := by
  apply List.ext_getElem (by simp); intro j _ hj2; by_cases hjeq : j = idx
  · subst hjeq; rw [List.getElem_set_self]
    rw [List.getElem?_eq_getElem hj2] at h; exact (Option.some.inj h).symm
  · rw [List.getElem_set_ne (Ne.symm hjeq)]
theorem ArrRep.set_wf_and_model {r : ArrRep} (hwf : r.wf) (rc idx : Nat) (val : Int)
    (elemRc : Bool := false) :
    (r.set rc idx val elemRc).wf ∧ (r.set rc idx val elemRc).model = r.model.set idx val := by
  cases r with
  | flat data sc prob strikes =>
      simp only [ArrRep.set]; split
      · next hge => exact ⟨trivial, (List.set_eq_of_length_le hge).symm⟩
      · split
        · next hsame => split <;> exact ⟨trivial, (list_set_eq_self_of_getElem? hsame).symm⟩
        · split
          · exact ⟨trivial, rfl⟩
          · split
            · have hb := buildNode_wf_and_toList (stepsForLen data.length) data
                (len_le_subCap_stepsForLen data.length)
              have hs := WNode.set_wf_and_toList hb.1 idx val
              exact ⟨⟨hs.1, by rw [hs.2, hb.2, List.length_set]⟩, by simp [ArrRep.model, hs.2, hb.2]⟩
            · exact ⟨trivial, rfl⟩
  | wtrie len steps root cd =>
      rcases hwf with ⟨hw, hlen⟩; simp only [ArrRep.set]; split
      · next hge =>
          exact ⟨⟨hw, hlen⟩, (List.set_eq_of_length_le (by omega : root.toList.length ≤ idx)).symm⟩
      · split
        · exact ⟨trivial, rfl⟩
        · have hs := WNode.set_wf_and_toList hw idx val
          exact ⟨⟨hs.1, by rw [hs.2, List.length_set, hlen]⟩, hs.2⟩
theorem ArrRep.set_wf {r : ArrRep} (hwf : r.wf) (rc idx : Nat) (val : Int) (e : Bool := false) : (r.set rc idx val e).wf := (ArrRep.set_wf_and_model hwf rc idx val e).1
theorem ArrRep.set_model {r : ArrRep} (hwf : r.wf) (rc idx : Nat) (val : Int) (e : Bool := false) : (r.set rc idx val e).model = r.model.set idx val := (ArrRep.set_wf_and_model hwf rc idx val e).2
theorem ArrRep.set_len {r : ArrRep} (hwf : r.wf) (rc idx : Nat) (val : Int) (elemRc : Bool := false) :
    (r.set rc idx val elemRc).len = r.len := by
  rw [ArrRep.len_eq_model (ArrRep.set_wf hwf rc idx val elemRc),
      ArrRep.set_model hwf rc idx val elemRc, List.length_set, ← ArrRep.len_eq_model hwf]
theorem ArrRep.set_at_same {r : ArrRep} (hwf : r.wf) (rc idx : Nat) (val : Int)
    (hlt : idx < r.len) (elemRc : Bool := false) : (r.set rc idx val elemRc).at idx = some val := by
  rw [ArrRep.at_eq_model (ArrRep.set_wf hwf rc idx val elemRc), ArrRep.set_model hwf rc idx val elemRc]
  have hlt' : idx < r.model.length := by rw [← ArrRep.len_eq_model hwf]; exact hlt
  rw [List.getElem?_eq_getElem (by simpa [List.length_set] using hlt'), List.getElem_set_self]
theorem ArrRep.set_at_other {r : ArrRep} (hwf : r.wf) (rc idx j : Nat) (val : Int)
    (hne : j ≠ idx) (elemRc : Bool := false) : (r.set rc idx val elemRc).at j = r.at j := by
  rw [ArrRep.at_eq_model (ArrRep.set_wf hwf rc idx val elemRc), ArrRep.set_model hwf rc idx val elemRc, ArrRep.at_eq_model hwf]
  by_cases hj : j < r.model.length
  · rw [List.getElem?_eq_getElem (by simpa [List.length_set] using hj),
        List.getElem?_eq_getElem hj, List.getElem_set_ne (Ne.symm hne)]
  · rw [List.getElem?_eq_none (by simpa [List.length_set] using Nat.le_of_not_lt hj),
        List.getElem?_eq_none (Nat.le_of_not_lt hj)]
structure TraceOp where
  rc : Nat
  idx : Nat
  val : Int
  deriving Repr, DecidableEq
def execTrace : ArrRep → List TraceOp → ArrRep
  | r, [] => r | r, op :: ops => execTrace (r.set op.rc op.idx op.val) ops
def specTrace : List Int → List TraceOp → List Int
  | xs, [] => xs | xs, op :: ops => specTrace (xs.set op.idx op.val) ops
theorem execTrace_refines_spec (r : ArrRep) (ops : List TraceOp) (hwf : r.wf) :
    (execTrace r ops).wf ∧ (execTrace r ops).model = specTrace r.model ops ∧
    (execTrace r ops).len = r.len := by
  induction ops generalizing r with
  | nil => exact ⟨hwf, rfl, rfl⟩
  | cons op rest ih =>
      have h1 := ArrRep.set_wf_and_model hwf op.rc op.idx op.val
      have h2 := ih (r.set op.rc op.idx op.val) h1.1
      exact ⟨h2.1, by rw [execTrace, h2.2.1, h1.2, specTrace],
             by rw [execTrace, h2.2.2, ArrRep.set_len hwf op.rc op.idx op.val]⟩
theorem transient_rc2_stays_flat (data : List Int) (idx : Nat) (val : Int)
    (hbig : data.length > COW_PROMOTE_MIN_LEN) (hlt : idx < data.length) (hdiff : data[idx]? ≠ some val) :
    (ArrRep.flat data false 0 0).set 2 idx val false =
      ArrRep.flat (data.set idx val) true (cowProbation data.length) 1 := by
  have hnotge : ¬ idx ≥ data.length := Nat.not_le_of_lt hlt
  simp [ArrRep.set, cowShouldPromote, recordStrike, hnotge, hdiff, hbig]
/-- Scalar flat arrays in `(512, 8192]` stay flat while `strikes < COW_HYST_STRIKES` (3). -/
theorem scalar_hysteresis_stays_flat (data : List Int) (prob strikes rc idx : Nat) (val : Int)
    (hbig : data.length > COW_PROMOTE_MIN_LEN) (hcap : data.length ≤ COW_HYST_MAX_LEN)
    (hstr : strikes < COW_HYST_STRIKES) (hlt : idx < data.length) (hrc : rc ≥ 2)
    (hdiff : data[idx]? ≠ some val) :
    ((ArrRep.flat data true prob strikes).set rc idx val false).isFlat = true := by
  have hnotge : ¬ idx ≥ data.length := Nat.not_le_of_lt hlt
  have hrc1 : rc ≠ 1 := by omega
  have hnp : cowShouldPromote data.length true strikes false = false := by
    unfold cowShouldPromote cowStrikeLimit COW_PROMOTE_MIN_LEN COW_HYST_MAX_LEN COW_HYST_STRIKES at *
    have h1 : ¬ data.length ≤ 512 := by omega
    have h2 : ¬ strikes ≥ 3 := by omega
    simp [h1, hcap, h2]
  simp [ArrRep.set, hnotge, hdiff, hrc1, hnp, ArrRep.isFlat]
/-- Once `strikes ≥ cowStrikeLimit len elemRc`, the next shared write promotes to `wtrie`. -/
theorem sustained_shared_demotes_wtrie (data : List Int) (prob strikes rc idx : Nat) (val : Int)
    (elemRc : Bool) (hbig : data.length > COW_PROMOTE_MIN_LEN)
    (hstr : strikes ≥ cowStrikeLimit data.length elemRc) (hlt : idx < data.length) (hrc : rc ≥ 2)
    (hdiff : data[idx]? ≠ some val) :
    ((ArrRep.flat data true prob strikes).set rc idx val elemRc).isFlat = false ∧
    ((ArrRep.flat data true prob strikes).set rc idx val elemRc).model = data.set idx val := by
  have hnotge : ¬ idx ≥ data.length := Nat.not_le_of_lt hlt
  have hrc1 : rc ≠ 1 := by omega
  have hp : cowShouldPromote data.length true strikes elemRc = true := by
    unfold cowShouldPromote; have h1 : ¬ data.length ≤ COW_PROMOTE_MIN_LEN := by omega
    simp [h1, hstr]
  refine ⟨by simp [ArrRep.set, hnotge, hdiff, hrc1, hp, ArrRep.isFlat],
          ArrRep.set_model (r := ArrRep.flat data true prob strikes) trivial rc idx val elemRc⟩
theorem wtrie_reflatten_restores_flat (len steps : Nat) (root : WNode) (idx : Nat) (val : Int)
    (hlt : idx < len) :
    (ArrRep.wtrie len steps root 0).set 1 idx val =
      ArrRep.flat (root.toList.set idx val) false 0 0 := by
  have hnotge : ¬ idx ≥ len := Nat.not_le_of_lt hlt; simp [ArrRep.set, hnotge]
theorem persistent_branch_noninterference {r : ArrRep} (hwf : r.wf) (i1 i2 j : Nat) (v1 v2 : Int) :
    (r.set 2 i1 v1).at j = (r.model.set i1 v1)[j]? ∧
    (r.set 2 i2 v2).at j = (r.model.set i2 v2)[j]? ∧ r.at j = r.model[j]? := by
  refine ⟨?_, ?_, ArrRep.at_eq_model hwf j⟩
  · rw [ArrRep.at_eq_model (ArrRep.set_wf hwf 2 i1 v1), ArrRep.set_model hwf]
  · rw [ArrRep.at_eq_model (ArrRep.set_wf hwf 2 i2 v2), ArrRep.set_model hwf]
/-! ## 5. Negative-Control Counterexamples -/
theorem neg_underfilled_child_breaks_lookup :
    ∃ n : WNode, ¬ WNodeWf 1 n ∧ n.at 1 1 ≠ n.toList[1]? := by
  refine ⟨WNode.inner [WNode.leaf [10], WNode.leaf [20]], ?_, ?_⟩
  · intro hwf; have h0 := hwf.2.2 0 (by decide); simp [WNode.toList, subCap, WLEAF_N] at h0
  · simp [WNode.at, WNode.toList, WNode.toListList, subCap, WLEAF_N]
theorem neg_wrong_steps_breaks_lookup :
    ∃ n : WNode, WNodeWf 0 n ∧ n.at 1 0 ≠ n.toList[0]? := by
  refine ⟨WNode.leaf [42], by simp [WNodeWf, WLEAF_N], by simp [WNode.at, WNode.toList]⟩
/-- Counterexample for the L35 bug: len=1000, sc=true, strikes=1 does NOT promote scalar arrays. -/
theorem neg_l35_len1000_strike1_no_promote : cowShouldPromote 1000 true 1 false = false ∧ cowShouldPromote 1000 true 3 false = true ∧ cowShouldPromote 9000 true 1 false = true := by decide
end W106WtrieHysteresisEquivSound
