/-!
# Zero-Trust Soundness Proof: Generational `Handle(T)` / `Assets(T)` ABA Safety
Standalone zero-trust Lean 4.36.0 proof (`lean --trust=0 -DwarningAsError=true`, zero imports,
all total terminating definitions) for ZedPL Wave `w108_90`:
1. Generational `Handle(T)` and `Assets(T)` arena model with `insert`, `get`, `replace`, `remove`.
2. Strict `WellFormed` invariants: array length alignment, payload-liveness coherence,
   free-list bounds, free-list duplicate freedom (`Nodup`), exact live/free-list disjointness
   and partition, exact `live_count = alive.count true`, and `live_count + free_list.length = cap`.
3. Generation monotonicity across all single-step operations and arbitrary multi-step traces.
4. Universal ABA safety: after `remove(h)` increments `gens[h.idx]`, every subsequent `get(h)`,
   `replace(h, v)`, or `remove(h)` returns `#staleHandle`, including after slot `h.idx` is
   reallocated from `free_list` any number of times.
5. Frame/non-interference properties (`insert`, `replace`, `remove`) and three negative controls.
-/
namespace ZedVerify.W108EcsHandleGenerationalSafetySound

/-! ## Section 1: Core Types (`Handle`, `AssetError`, `AssetRes`, `Assets`) -/
structure Handle (T : Type) where
  idx : Nat
  gen : Nat
  deriving DecidableEq, Repr
inductive AssetError where
  | staleHandle
  deriving DecidableEq, Repr
inductive AssetRes (α : Type) where
  | ok (val : α)
  | err (e : AssetError)
  deriving DecidableEq, Repr
structure Assets (T : Type) where
  slots      : List (Option T)
  gens       : List Nat
  alive      : List Bool
  free_list  : List Nat
  live_count : Nat
def Assets.empty {T : Type} : Assets T :=
  { slots := [], gens := [], alive := [], free_list := [], live_count := 0 }
def Assets.get {T : Type} (a : Assets T) (h : Handle T) : AssetRes T :=
  match a.alive[h.idx]?, a.gens[h.idx]?, a.slots[h.idx]? with
  | some true, some g, some (some v) => if g == h.gen then .ok v else .err .staleHandle
  | _, _, _ => .err .staleHandle
def Assets.replace {T : Type} (a : Assets T) (h : Handle T) (v : T) : AssetRes (Assets T) :=
  match a.alive[h.idx]?, a.gens[h.idx]? with
  | some true, some g =>
      if g == h.gen then .ok { a with slots := a.slots.set h.idx (some v) } else .err .staleHandle
  | _, _ => .err .staleHandle
def Assets.insert {T : Type} (a : Assets T) (v : T) : Assets T × Handle T :=
  match a.free_list with
  | idx :: rest =>
      let g := a.gens[idx]?.getD 0
      ({ slots := a.slots.set idx (some v), gens := a.gens, alive := a.alive.set idx true
       , free_list := rest, live_count := a.live_count + 1 }, { idx := idx, gen := g })
  | [] =>
      let idx := a.slots.length
      ({ slots := a.slots ++ [some v], gens := a.gens ++ [0], alive := a.alive ++ [true]
       , free_list := [], live_count := a.live_count + 1 }, { idx := idx, gen := 0 })
def Assets.remove {T : Type} (a : Assets T) (h : Handle T) : AssetRes (Assets T × T) :=
  match a.alive[h.idx]?, a.gens[h.idx]?, a.slots[h.idx]? with
  | some true, some g, some (some v) =>
      if g == h.gen then
        .ok ({ slots := a.slots.set h.idx none, gens := a.gens.set h.idx (g + 1)
             , alive := a.alive.set h.idx false, free_list := h.idx :: a.free_list
             , live_count := a.live_count - 1 }, v)
      else .err .staleHandle
  | _, _, _ => .err .staleHandle

/-! ## Section 2: Helper Lemmas & Exact Operation Characterizations -/
theorem list_count_true_set_true :
    ∀ (xs : List Bool) (i : Nat), xs[i]? = some false → (xs.set i true).count true = xs.count true + 1
  | [], _, h => by simp at h
  | x :: xs, 0, h => by simp at h; subst h; simp [List.set]
  | x :: xs, i + 1, h => by
      simp only [List.getElem?_cons_succ] at h
      have ih := list_count_true_set_true xs i h; simp [List.set, List.count_cons, ih]; omega
theorem list_count_true_set_false :
    ∀ (xs : List Bool) (i : Nat), xs[i]? = some true → (xs.set i false).count true + 1 = xs.count true
  | [], _, h => by simp at h
  | x :: xs, 0, h => by simp at h; subst h; simp [List.set]
  | x :: xs, i + 1, h => by
      simp only [List.getElem?_cons_succ] at h
      have ih := list_count_true_set_false xs i h; simp [List.set, List.count_cons]; omega
theorem list_count_true_pos_of_getElem? :
    ∀ (xs : List Bool) (i : Nat), xs[i]? = some true → 0 < xs.count true
  | [], _, h => by simp at h
  | x :: xs, 0, h => by simp at h; subst h; simp
  | x :: xs, i + 1, h => by
      simp only [List.getElem?_cons_succ] at h
      have ih := list_count_true_pos_of_getElem? xs i h; simp [List.count_cons]; omega
theorem list_getElem?_append_singleton_self {α : Type} (xs : List α) (x : α) :
    (xs ++ [x])[xs.length]? = some x := by simp
theorem Assets.get_ok_iff {T : Type} {a : Assets T} {h : Handle T} {v : T} :
    a.get h = .ok v ↔
      a.alive[h.idx]? = some true ∧ a.gens[h.idx]? = some h.gen ∧ a.slots[h.idx]? = some (some v) := by
  unfold Assets.get; constructor
  · intro hk; split at hk
    · rename_i _ _ _ g w hal hgen hsl; split at hk
      · rename_i hbeq; have hg := beq_iff_eq.mp hbeq
        injection hk with hw; subst hg; subst hw; exact ⟨hal, hgen, hsl⟩
      · cases hk
    · cases hk
  · rintro ⟨hal, hgen, hsl⟩; simp [hal, hgen, hsl]
theorem Assets.replace_ok_iff {T : Type} {a a' : Assets T} {h : Handle T} {v : T} :
    a.replace h v = .ok a' ↔
      a.alive[h.idx]? = some true ∧ a.gens[h.idx]? = some h.gen ∧
      a' = { a with slots := a.slots.set h.idx (some v) } := by
  unfold Assets.replace; constructor
  · intro hk; split at hk
    · rename_i _ _ g hal hgen; split at hk
      · rename_i hbeq; have hg := beq_iff_eq.mp hbeq
        injection hk with ha'; subst hg; exact ⟨hal, hgen, ha'.symm⟩
      · cases hk
    · cases hk
  · rintro ⟨hal, hgen, rfl⟩; simp [hal, hgen]
theorem Assets.remove_ok_iff {T : Type} {a a' : Assets T} {h : Handle T} {v : T} :
    a.remove h = .ok (a', v) ↔
      a.alive[h.idx]? = some true ∧ a.gens[h.idx]? = some h.gen ∧ a.slots[h.idx]? = some (some v) ∧
      a' = { slots := a.slots.set h.idx none, gens := a.gens.set h.idx (h.gen + 1)
           , alive := a.alive.set h.idx false, free_list := h.idx :: a.free_list
           , live_count := a.live_count - 1 } := by
  unfold Assets.remove; constructor
  · intro hk; split at hk
    · rename_i _ _ _ g w hal hgen hsl; split at hk
      · rename_i hbeq; have hg := beq_iff_eq.mp hbeq
        injection hk with hpair; injection hpair with ha' hw
        subst hg; subst hw; exact ⟨hal, hgen, hsl, ha'.symm⟩
      · cases hk
    · cases hk
  · rintro ⟨hal, hgen, hsl, rfl⟩; simp [hal, hgen, hsl]

/-! ## Section 3: Strict `WellFormed` Invariants -/
structure Assets.WellFormed {T : Type} (a : Assets T) : Prop where
  slots_len      : a.slots.length = a.gens.length
  alive_len      : a.alive.length = a.gens.length
  slot_live      : ∀ i, i < a.gens.length → a.alive[i]? = some true → ∃ v, a.slots[i]? = some (some v)
  slot_dead      : ∀ i, i < a.gens.length → a.alive[i]? = some false → a.slots[i]? = some none
  free_bounds    : ∀ idx ∈ a.free_list, idx < a.gens.length
  free_nodup     : a.free_list.Nodup
  free_iff_dead  : ∀ i, i < a.gens.length → (i ∈ a.free_list ↔ a.alive[i]? = some false)
  live_count_eq  : a.live_count = a.alive.count true
  live_plus_free : a.live_count + a.free_list.length = a.gens.length
/-- Live slots are strictly disjoint from `free_list`. -/
theorem Assets.wf_live_free_disjoint {T : Type} {a : Assets T} (hwf : a.WellFormed)
    (i : Nat) (hlive : a.alive[i]? = some true) : i ∉ a.free_list := fun hmem => by
  have hdead := (hwf.free_iff_dead i (hwf.free_bounds i hmem)).mp hmem; rw [hlive] at hdead; cases hdead
/-- Conservation law: live count plus free-list length equals total slot capacity. -/
theorem Assets.wf_live_count_conservation {T : Type} {a : Assets T} (hwf : a.WellFormed) :
    a.live_count + a.free_list.length = a.gens.length := hwf.live_plus_free
/-- Exact live-count equality with the count of `true` entries in `alive`. -/
theorem Assets.wf_live_count_exact {T : Type} {a : Assets T} (hwf : a.WellFormed) :
    a.live_count = a.alive.count true := hwf.live_count_eq
theorem Assets.empty_wf {T : Type} : (Assets.empty : Assets T).WellFormed where
  slots_len := rfl; alive_len := rfl
  slot_live := by intro _ hi; simp [Assets.empty] at hi
  slot_dead := by intro _ hi; simp [Assets.empty] at hi
  free_bounds := by intro _ hm; simp [Assets.empty] at hm
  free_nodup := by simp [Assets.empty]
  free_iff_dead := by intro _ hi; simp [Assets.empty] at hi
  live_count_eq := rfl; live_plus_free := rfl

/-! ## Section 4: Invariant Preservation Under `insert`, `replace`, and `remove` -/
theorem Assets.insert_wf {T : Type} {a : Assets T} (hwf : a.WellFormed) (v : T) :
    (a.insert v).1.WellFormed := by
  unfold Assets.insert; cases hfl : a.free_list with
  | nil =>
      have hcap := hwf.slots_len; have hal := hwf.alive_len
      refine { slots_len := by simp [hcap], alive_len := by simp [hal]
               slot_live := ?_, slot_dead := ?_
               free_bounds := by intro _ hm; cases hm
               free_nodup := by simp, free_iff_dead := ?_
               live_count_eq := by simp [hwf.live_count_eq]
               live_plus_free := by have h := hwf.live_plus_free; rw [hfl] at h; simp at h ⊢; omega }
      · intro i hi hlive; simp only [List.length_append, List.length_singleton] at hi
        by_cases hlt : i < a.gens.length
        · rw [List.getElem?_append_left (by omega)] at hlive
          obtain ⟨w, hw⟩ := hwf.slot_live i hlt hlive
          exact ⟨w, by rw [List.getElem?_append_left (by omega)]; exact hw⟩
        · have heq : i = a.gens.length := by omega
          subst heq; refine ⟨v, ?_⟩; rw [← hcap]; exact list_getElem?_append_singleton_self a.slots (some v)
      · intro i hi hdead; simp only [List.length_append, List.length_singleton] at hi
        by_cases hlt : i < a.gens.length
        · rw [List.getElem?_append_left (by omega)] at hdead
          have hm := (hwf.free_iff_dead i hlt).mpr hdead; rw [hfl] at hm; cases hm
        · have heq : i = a.gens.length := by omega
          subst heq; rw [← hal, list_getElem?_append_singleton_self] at hdead; cases hdead
      · intro i hi; simp only [List.length_append, List.length_singleton] at hi; constructor
        · intro hm; cases hm
        · intro hdead
          by_cases hlt : i < a.gens.length
          · rw [List.getElem?_append_left (by omega)] at hdead
            have hm := (hwf.free_iff_dead i hlt).mpr hdead; rw [hfl] at hm; cases hm
          · have heq : i = a.gens.length := by omega
            subst heq; rw [← hal, list_getElem?_append_singleton_self] at hdead; cases hdead
  | cons idx rest =>
      have hcap := hwf.slots_len; have hal := hwf.alive_len
      have hidx_mem : idx ∈ a.free_list := by rw [hfl]; simp
      have hidx_lt : idx < a.gens.length := hwf.free_bounds idx hidx_mem
      have hidx_dead : a.alive[idx]? = some false := (hwf.free_iff_dead idx hidx_lt).mp hidx_mem
      have hnodup : idx ∉ rest ∧ rest.Nodup := by
        have hn := hwf.free_nodup; rw [hfl] at hn; exact List.nodup_cons.mp hn
      refine { slots_len := by simp [hcap], alive_len := by simp [hal]
               slot_live := ?_, slot_dead := ?_
               free_bounds := fun j hj => hwf.free_bounds j (by rw [hfl]; exact List.mem_cons_of_mem idx hj)
               free_nodup := hnodup.2, free_iff_dead := ?_
               live_count_eq := by simp [hwf.live_count_eq, list_count_true_set_true a.alive idx hidx_dead]
               live_plus_free := by have h := hwf.live_plus_free; rw [hfl] at h; simp at h ⊢; omega }
      · intro i hi hlive; by_cases heq : i = idx
        · subst heq; exact ⟨v, List.getElem?_set_self (by omega)⟩
        · rw [List.getElem?_set_ne (Ne.symm heq)] at hlive
          obtain ⟨w, hw⟩ := hwf.slot_live i hi hlive
          exact ⟨w, by rw [List.getElem?_set_ne (Ne.symm heq)]; exact hw⟩
      · intro i hi hdead; by_cases heq : i = idx
        · subst heq; rw [List.getElem?_set_self (by omega)] at hdead; cases hdead
        · rw [List.getElem?_set_ne (Ne.symm heq)] at hdead ⊢; exact hwf.slot_dead i hi hdead
      · intro i hi; by_cases heq : i = idx
        · subst heq; constructor
          · intro hm; exact absurd hm hnodup.1
          · intro hdead; rw [List.getElem?_set_self (by omega)] at hdead; cases hdead
        · rw [List.getElem?_set_ne (Ne.symm heq)]
          refine ⟨fun hm => (hwf.free_iff_dead i hi).mp (by rw [hfl]; exact List.mem_cons_of_mem idx hm),
                  fun hdead => ?_⟩
          have hm := (hwf.free_iff_dead i hi).mpr hdead; rw [hfl] at hm
          rcases List.mem_cons.mp hm with rfl | hrest
          · exact absurd rfl heq
          · exact hrest
theorem Assets.replace_wf {T : Type} {a a' : Assets T} {h : Handle T} {v : T}
    (hwf : a.WellFormed) (hrep : a.replace h v = .ok a') : a'.WellFormed := by
  obtain ⟨hal, hgen, rfl⟩ := Assets.replace_ok_iff.mp hrep
  have hlt : h.idx < a.gens.length := (List.getElem?_eq_some_iff.mp hgen).1; have hcap := hwf.slots_len
  refine { slots_len := by simp [hcap], alive_len := hwf.alive_len, slot_live := ?_, slot_dead := ?_
           free_bounds := hwf.free_bounds, free_nodup := hwf.free_nodup
           free_iff_dead := hwf.free_iff_dead, live_count_eq := hwf.live_count_eq
           live_plus_free := hwf.live_plus_free }
  · intro i hi hlive; by_cases heq : i = h.idx
    · subst heq; exact ⟨v, List.getElem?_set_self (by omega)⟩
    · rw [List.getElem?_set_ne (Ne.symm heq)]; exact hwf.slot_live i hi hlive
  · intro i hi hdead; by_cases heq : i = h.idx
    · subst heq; rw [hal] at hdead; cases hdead
    · rw [List.getElem?_set_ne (Ne.symm heq)]; exact hwf.slot_dead i hi hdead
theorem Assets.remove_wf {T : Type} {a a' : Assets T} {h : Handle T} {v : T}
    (hwf : a.WellFormed) (hrem : a.remove h = .ok (a', v)) : a'.WellFormed := by
  obtain ⟨hal, hgen, _, rfl⟩ := Assets.remove_ok_iff.mp hrem
  have hlt : h.idx < a.gens.length := (List.getElem?_eq_some_iff.mp hgen).1
  have hcap := hwf.slots_len; have hal_len := hwf.alive_len
  have hnotfree : h.idx ∉ a.free_list := Assets.wf_live_free_disjoint hwf h.idx hal
  have hpos : 0 < a.alive.count true := list_count_true_pos_of_getElem? a.alive h.idx hal
  have hcnt := list_count_true_set_false a.alive h.idx hal
  refine { slots_len := by simp [hcap], alive_len := by simp [hal_len]
           slot_live := ?_, slot_dead := ?_
           free_bounds := by
             intro j hj; simp only [List.length_set]
             rcases List.mem_cons.mp hj with rfl | hrest
             · exact hlt
             · exact hwf.free_bounds j hrest
           free_nodup := List.nodup_cons.mpr ⟨hnotfree, hwf.free_nodup⟩, free_iff_dead := ?_
           live_count_eq := by have hlc := hwf.live_count_eq; dsimp; omega
           live_plus_free := by have hsum := hwf.live_plus_free; have hlc := hwf.live_count_eq; simp; omega }
  · intro i hi hlive; simp only [List.length_set] at hi; by_cases heq : i = h.idx
    · subst heq; rw [List.getElem?_set_self (by omega)] at hlive; cases hlive
    · rw [List.getElem?_set_ne (Ne.symm heq)] at hlive ⊢; exact hwf.slot_live i hi hlive
  · intro i hi hdead; simp only [List.length_set] at hi; by_cases heq : i = h.idx
    · subst heq; exact List.getElem?_set_self (by omega)
    · rw [List.getElem?_set_ne (Ne.symm heq)] at hdead ⊢; exact hwf.slot_dead i hi hdead
  · intro i hi; simp only [List.length_set] at hi; by_cases heq : i = h.idx
    · subst heq; exact ⟨fun _ => List.getElem?_set_self (by omega), fun _ => List.mem_cons_self⟩
    · rw [List.getElem?_set_ne (Ne.symm heq)]
      refine ⟨fun hm => ?_, fun hdead => List.mem_cons_of_mem h.idx ((hwf.free_iff_dead i hi).mpr hdead)⟩
      rcases List.mem_cons.mp hm with rfl | hrest
      · exact absurd rfl heq
      · exact (hwf.free_iff_dead i hi).mp hrest

/-! ## Section 5: Multi-Step Traces and Generation Monotonicity -/
inductive AssetsOp (T : Type) where
  | insert (v : T) | replace (h : Handle T) (v : T) | remove (h : Handle T) | get (h : Handle T)
def Assets.step {T : Type} (a : Assets T) : AssetsOp T → Assets T
  | .insert v => (a.insert v).1
  | .replace h v => match a.replace h v with | .ok a' => a' | .err _ => a
  | .remove h => match a.remove h with | .ok (a', _) => a' | .err _ => a
  | .get _ => a
def Assets.runTrace {T : Type} (a : Assets T) (ops : List (AssetsOp T)) : Assets T :=
  ops.foldl Assets.step a
theorem Assets.step_wf {T : Type} {a : Assets T} (hwf : a.WellFormed) (op : AssetsOp T) :
    (a.step op).WellFormed := by
  cases op with
  | insert v => exact Assets.insert_wf hwf v
  | replace h v =>
      simp only [Assets.step]; cases hrep : a.replace h v with
      | ok _ => exact Assets.replace_wf hwf hrep | err _ => exact hwf
  | remove h =>
      simp only [Assets.step]; cases hrem : a.remove h with
      | ok _ => exact Assets.remove_wf hwf hrem | err _ => exact hwf
  | get _ => exact hwf
theorem Assets.runTrace_wf {T : Type} {a : Assets T} (hwf : a.WellFormed)
    (ops : List (AssetsOp T)) : (a.runTrace ops).WellFormed := by
  induction ops generalizing a with
  | nil => exact hwf | cons op _ ih => exact ih (Assets.step_wf hwf op)
theorem Assets.insert_gen_mono {T : Type} {a : Assets T} {v : T} {i g : Nat}
    (hg : a.gens[i]? = some g) : ∃ g', (a.insert v).1.gens[i]? = some g' ∧ g ≤ g' := by
  unfold Assets.insert; cases a.free_list with
  | nil => exact ⟨g, by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp hg).1]; exact hg, Nat.le_refl g⟩
  | cons _ _ => exact ⟨g, hg, Nat.le_refl g⟩
theorem Assets.remove_gen_spec {T : Type} {a a' : Assets T} {h : Handle T} {v : T}
    (hrem : a.remove h = .ok (a', v)) :
    a'.gens[h.idx]? = some (h.gen + 1) ∧ (∀ i, i ≠ h.idx → a'.gens[i]? = a.gens[i]?) ∧
    a'.alive[h.idx]? = some false ∧ h.idx ∈ a'.free_list := by
  obtain ⟨hal, hgen, _, rfl⟩ := Assets.remove_ok_iff.mp hrem
  exact ⟨List.getElem?_set_self (List.getElem?_eq_some_iff.mp hgen).1,
         fun _ hne => List.getElem?_set_ne (Ne.symm hne),
         List.getElem?_set_self (List.getElem?_eq_some_iff.mp hal).1, List.mem_cons_self⟩
theorem Assets.step_gen_mono {T : Type} {a : Assets T} (op : AssetsOp T) {i g : Nat}
    (hg : a.gens[i]? = some g) : ∃ g', (a.step op).gens[i]? = some g' ∧ g ≤ g' := by
  cases op with
  | insert _ => exact Assets.insert_gen_mono hg
  | replace h v =>
      simp only [Assets.step]; cases hrep : a.replace h v with
      | ok _ => obtain ⟨_, _, rfl⟩ := Assets.replace_ok_iff.mp hrep; exact ⟨g, hg, Nat.le_refl g⟩
      | err _ => exact ⟨g, hg, Nat.le_refl g⟩
  | remove h =>
      simp only [Assets.step]; cases hrem : a.remove h with
      | ok _ =>
          obtain ⟨_, hgen_h, _, _⟩ := Assets.remove_ok_iff.mp hrem
          obtain ⟨hinc, hoth, _, _⟩ := Assets.remove_gen_spec hrem
          by_cases heq : i = h.idx
          · subst heq; rw [hg] at hgen_h; injection hgen_h with hge; exact ⟨h.gen + 1, hinc, by omega⟩
          · exact ⟨g, by rw [hoth i heq]; exact hg, Nat.le_refl g⟩
      | err _ => exact ⟨g, hg, Nat.le_refl g⟩
  | get _ => exact ⟨g, hg, Nat.le_refl g⟩
theorem Assets.runTrace_gen_mono {T : Type} (a : Assets T) (ops : List (AssetsOp T)) {i g : Nat}
    (hg : a.gens[i]? = some g) : ∃ g', (a.runTrace ops).gens[i]? = some g' ∧ g ≤ g' := by
  induction ops generalizing a g with
  | nil => exact ⟨g, hg, Nat.le_refl g⟩
  | cons op _ ih =>
      obtain ⟨_, hg1, hle1⟩ := Assets.step_gen_mono op hg
      obtain ⟨g2, hg2, hle2⟩ := ih (a.step op) hg1
      exact ⟨g2, hg2, Nat.le_trans hle1 hle2⟩

/-! ## Section 6: Universal ABA Safety (Stale-Handle Permanence) -/
theorem Assets.get_stale_of_gen_lt {T : Type} {a : Assets T} {h : Handle T} {g : Nat}
    (hg : a.gens[h.idx]? = some g) (hlt : h.gen < g) : a.get h = .err .staleHandle := by
  unfold Assets.get; rcases a.alive[h.idx]? with _ | (_ | _) <;> try rfl
  rcases a.slots[h.idx]? with _ | (_ | _) <;> simp [hg, beq_false_of_ne (Nat.ne_of_gt hlt)]
theorem Assets.replace_stale_of_gen_lt {T : Type} {a : Assets T} {h : Handle T} {v : T} {g : Nat}
    (hg : a.gens[h.idx]? = some g) (hlt : h.gen < g) : a.replace h v = .err .staleHandle := by
  unfold Assets.replace; rcases a.alive[h.idx]? with _ | (_ | _) <;> try rfl
  simp [hg, beq_false_of_ne (Nat.ne_of_gt hlt)]
theorem Assets.remove_stale_of_gen_lt {T : Type} {a : Assets T} {h : Handle T} {g : Nat}
    (hg : a.gens[h.idx]? = some g) (hlt : h.gen < g) : a.remove h = .err .staleHandle := by
  unfold Assets.remove; rcases a.alive[h.idx]? with _ | (_ | _) <;> try rfl
  rcases a.slots[h.idx]? with _ | (_ | _) <;> simp [hg, beq_false_of_ne (Nat.ne_of_gt hlt)]
/-- **Main Theorem 1 (Eternal ABA Safety for `get`)**:
    After `remove(h)` increments `gens[h.idx]`, EVERY subsequent `get(h)` after ANY trace `ops`
    (including arbitrary reallocations of `h.idx` from `free_list`) returns `#staleHandle`. -/
theorem Assets.aba_trace_get_stale {T : Type} {a a1 : Assets T} {h : Handle T} {v1 : T}
    (hrem : a.remove h = .ok (a1, v1)) (ops : List (AssetsOp T)) :
    (a1.runTrace ops).get h = .err .staleHandle := by
  obtain ⟨hinc, _, _, _⟩ := Assets.remove_gen_spec hrem
  obtain ⟨_, hg', hle⟩ := a1.runTrace_gen_mono ops hinc
  exact Assets.get_stale_of_gen_lt hg' (by omega)
/-- **Main Theorem 2 (Eternal ABA Safety for `replace`)**:
    After `remove(h)` increments `gens[h.idx]`, EVERY subsequent `replace(h, v2)` after ANY
    trace `ops` (including arbitrary reallocations of `h.idx` from `free_list`) returns `#staleHandle`. -/
theorem Assets.aba_trace_replace_stale {T : Type} {a a1 : Assets T} {h : Handle T} {v1 v2 : T}
    (hrem : a.remove h = .ok (a1, v1)) (ops : List (AssetsOp T)) :
    (a1.runTrace ops).replace h v2 = .err .staleHandle := by
  obtain ⟨hinc, _, _, _⟩ := Assets.remove_gen_spec hrem
  obtain ⟨_, hg', hle⟩ := a1.runTrace_gen_mono ops hinc
  exact Assets.replace_stale_of_gen_lt hg' (by omega)
/-- **Main Theorem 3 (Double-Remove Prevention)**:
    After `remove(h)` succeeds, EVERY subsequent `remove(h)` after ANY trace `ops` returns `#staleHandle`. -/
theorem Assets.aba_trace_remove_stale {T : Type} {a a1 : Assets T} {h : Handle T} {v1 : T}
    (hrem : a.remove h = .ok (a1, v1)) (ops : List (AssetsOp T)) :
    (a1.runTrace ops).remove h = .err .staleHandle := by
  obtain ⟨hinc, _, _, _⟩ := Assets.remove_gen_spec hrem
  obtain ⟨_, hg', hle⟩ := a1.runTrace_gen_mono ops hinc
  exact Assets.remove_stale_of_gen_lt hg' (by omega)
/-- **Main Theorem 4 (Explicit Free-List Reallocation ABA Scenario)**:
    After `remove(h)` pushes `h.idx` onto `free_list`, the next `insert(v2)` reallocates
    slot `h.idx` with generation `h.gen + 1`: `h2` reads `v2`, while `h` fails both `get`
    and `replace` with `#staleHandle`. -/
theorem Assets.remove_then_realloc_aba_safe {T : Type} {a a1 : Assets T} {h : Handle T} {v1 v2 v3 : T}
    (hwf : a.WellFormed) (hrem : a.remove h = .ok (a1, v1)) :
    let res := a1.insert v2; let a2 := res.1; let h2 := res.2
    h2.idx = h.idx ∧ h2.gen = h.gen + 1 ∧ h2 ≠ h ∧
    a2.get h2 = .ok v2 ∧ a2.get h = .err .staleHandle ∧ a2.replace h v3 = .err .staleHandle := by
  have hwf1 : a1.WellFormed := Assets.remove_wf hwf hrem
  obtain ⟨hinc, _, _, _⟩ := Assets.remove_gen_spec hrem
  obtain ⟨_, _, _, ha1⟩ := Assets.remove_ok_iff.mp hrem
  have hfl : a1.free_list = h.idx :: a.free_list := by rw [ha1]
  have hlt : h.idx < a1.gens.length := (List.getElem?_eq_some_iff.mp hinc).1
  have hidx_eq : (a1.insert v2).2.idx = h.idx := by simp [Assets.insert, hfl]
  have hgen_eq : (a1.insert v2).2.gen = h.gen + 1 := by simp [Assets.insert, hfl, hinc]
  have hne : (a1.insert v2).2 ≠ h := fun heq => by have := congrArg Handle.gen heq; omega
  have hget_new : (a1.insert v2).1.get (a1.insert v2).2 = .ok v2 := by
    simp only [Assets.insert, hfl, hinc, Option.getD_some, Assets.get]
    rw [List.getElem?_set_self (by rw [hwf1.alive_len]; exact hlt),
        List.getElem?_set_self (by rw [hwf1.slots_len]; exact hlt)]; simp
  exact ⟨hidx_eq, hgen_eq, hne, hget_new,
         Assets.aba_trace_get_stale hrem [.insert v2], Assets.aba_trace_replace_stale hrem [.insert v2]⟩

/-! ## Section 7: Functional Correctness and Frame Non-Interference -/
theorem Assets.insert_get_self {T : Type} {a : Assets T} (hwf : a.WellFormed) (v : T) :
    (a.insert v).1.get (a.insert v).2 = .ok v := by
  unfold Assets.insert Assets.get; cases hfl : a.free_list with
  | nil =>
      simp only [hwf.slots_len]
      rw [← hwf.alive_len, list_getElem?_append_singleton_self,
          hwf.alive_len, list_getElem?_append_singleton_self,
          ← hwf.slots_len, list_getElem?_append_singleton_self]; simp
  | cons idx _ =>
      have hlt : idx < a.gens.length := hwf.free_bounds idx (by rw [hfl]; simp)
      have hg : a.gens[idx]? = some (a.gens[idx]'hlt) := List.getElem?_eq_getElem hlt
      simp only [hg, Option.getD_some]
      rw [List.getElem?_set_self (by rw [hwf.alive_len]; exact hlt),
          List.getElem?_set_self (by rw [hwf.slots_len]; exact hlt)]; simp
theorem Assets.insert_preserves_live {T : Type} {a : Assets T} {h : Handle T} {v w : T}
    (hwf : a.WellFormed) (hget : a.get h = .ok w) : (a.insert v).1.get h = .ok w := by
  obtain ⟨hal, hgen, hsl⟩ := Assets.get_ok_iff.mp hget
  have hlt : h.idx < a.gens.length := (List.getElem?_eq_some_iff.mp hgen).1
  apply Assets.get_ok_iff.mpr; unfold Assets.insert; cases hfl : a.free_list with
  | nil =>
      exact ⟨by rw [List.getElem?_append_left (by rw [hwf.alive_len]; exact hlt)]; exact hal,
             by rw [List.getElem?_append_left hlt]; exact hgen,
             by rw [List.getElem?_append_left (by rw [hwf.slots_len]; exact hlt)]; exact hsl⟩
  | cons idx _ =>
      have hne : idx ≠ h.idx := fun heq => by
        subst heq; exact Assets.wf_live_free_disjoint hwf h.idx hal (by rw [hfl]; simp)
      exact ⟨by rw [List.getElem?_set_ne hne]; exact hal, hgen, by rw [List.getElem?_set_ne hne]; exact hsl⟩
theorem Assets.replace_get_self {T : Type} {a a' : Assets T} {h : Handle T} {v : T}
    (hwf : a.WellFormed) (hrep : a.replace h v = .ok a') : a'.get h = .ok v := by
  obtain ⟨hal, hgen, rfl⟩ := Assets.replace_ok_iff.mp hrep
  have hlt : h.idx < a.gens.length := (List.getElem?_eq_some_iff.mp hgen).1
  exact Assets.get_ok_iff.mpr ⟨hal, hgen, List.getElem?_set_self (by rw [hwf.slots_len]; exact hlt)⟩
theorem Assets.replace_preserves_other {T : Type} {a a' : Assets T} {h h2 : Handle T} {v : T}
    (hrep : a.replace h v = .ok a') (hne : h2.idx ≠ h.idx) : a'.get h2 = a.get h2 := by
  obtain ⟨_, _, rfl⟩ := Assets.replace_ok_iff.mp hrep
  unfold Assets.get; rw [List.getElem?_set_ne (Ne.symm hne)]
theorem Assets.remove_preserves_other {T : Type} {a a' : Assets T} {h h2 : Handle T} {v : T}
    (hrem : a.remove h = .ok (a', v)) (hne : h2.idx ≠ h.idx) : a'.get h2 = a.get h2 := by
  obtain ⟨_, _, _, rfl⟩ := Assets.remove_ok_iff.mp hrem; unfold Assets.get
  rw [List.getElem?_set_ne (Ne.symm hne), List.getElem?_set_ne (Ne.symm hne), List.getElem?_set_ne (Ne.symm hne)]
theorem Assets.live_handles_unique_at_idx {T : Type} {a : Assets T} {h1 h2 : Handle T} {v1 v2 : T}
    (hg1 : a.get h1 = .ok v1) (hg2 : a.get h2 = .ok v2) (hidx : h1.idx = h2.idx) : h1 = h2 := by
  obtain ⟨_, hgen1, _⟩ := Assets.get_ok_iff.mp hg1; obtain ⟨_, hgen2, _⟩ := Assets.get_ok_iff.mp hg2
  cases h1; cases h2; simp only at hidx; subst hidx; rw [hgen1] at hgen2; injection hgen2 with hge; subst hge; rfl

/-! ## Section 8: Negative Controls -/
def buggyRemoveNoGenBump {T : Type} (a : Assets T) (h : Handle T) : Assets T :=
  { slots := a.slots.set h.idx none, gens := a.gens, alive := a.alive.set h.idx false
  , free_list := h.idx :: a.free_list, live_count := a.live_count - 1 }
/-- **Negative Control 1 (No Generation Bump → ABA Vulnerability)**. -/
theorem neg_ctrl_no_gen_bump_causes_aba :
    let r1 := (Assets.empty : Assets Nat).insert 42
    let r2 := (buggyRemoveNoGenBump r1.1 r1.2).insert 99
    r2.1.get r1.2 = .ok 99 := by decide
def badDupFreeAssets : Assets Nat :=
  { slots := [none], gens := [1], alive := [false], free_list := [0, 0], live_count := 0 }
/-- **Negative Control 2 (Duplicate Free-List Entry → Aliasing & `WellFormed` Violation)**. -/
theorem neg_ctrl_dup_free_list_aliases :
    ¬ badDupFreeAssets.WellFormed ∧
    let r1 := badDupFreeAssets.insert 10; let r2 := r1.1.insert 20
    r1.2 = r2.2 ∧ r2.1.get r1.2 = .ok 20 := by
  refine ⟨fun hwf => ?_, by decide⟩; have h := hwf.free_nodup; simp [badDupFreeAssets] at h
def badLiveCountAssets : Assets Nat :=
  { slots := [some 7], gens := [0], alive := [true], free_list := [], live_count := 0 }
/-- **Negative Control 3 (Desynchronized `live_count` Violates `WellFormed`)**. -/
theorem neg_ctrl_bad_live_count_not_wf : ¬ badLiveCountAssets.WellFormed := by
  intro hwf; have h := hwf.live_count_eq; simp [badLiveCountAssets] at h

end ZedVerify.W108EcsHandleGenerationalSafetySound
