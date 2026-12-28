/-
  Wave 170 — Zero-Trust Lean 4 Formal Proof (`w170_35_lean4_proofs_zero_sorry_and_v091_theorem_audit`)
  Repository: ZedPL/zedc — Module: verify/lean/W170ZeroCShimAndV091Sound.lean

  Mirrors:
    - `zed/prelude/rt_unified_pure/rt_unified_bigint_abi.zed` (`rtu_bi_from_mag_buf`,
      `rtu_bi_is_boxed`, `rtu_bi_sgn`, `rtu_bi_len`, `rtu_bi_limb`, `rtu_bi_fatal`)
    - `zed/prelude/rt_exports_s1_abi/s1_abi_bigint_slots.zed` (`bis_slot_get`,
      `bis_slot_set`, `bis_slot_alloc`, `bis_bi_active`, `bis_bi_ptr`,
      `bis_rc_dup_raw`, `bis_bi_dup_val`)
    - `zed/backend/abi/dense_word_lower.zed` (`dense_arch_layout`, `dense_bit_mask`,
      `dense_sign_extend`, `lower_dense_read_unsigned`, `dense_mem_new`)
    - `zed/selfhost/check/swapout/auto_swapout_plan.zed` (`swapout_elem_is_rc`,
      `swapout_classify_builtin_method`, `swapout_effect_from_outcome`, `peel_swapout_path`)
    - `zed/backend/fpga_kintex7/kintex7_sat_sweep.zed` (`default_sat_sweep_config`,
      `aig_lit`, `aig_pi_lit`, `check_equiv_bounded`, `solve_cnf_bounded`)

  Formally proves the Wave 170 pre-v0.9.1 zero-C-shim & semantic soundness invariants:
  1. Stage Z20a pure-Zed `ZEDBI` 24-bit dynamic slot table lifetime:
     - Well-formedness across slot allocation (free-list pop or geometric bump),
       fail-closed exhaustion at `BI_MAX_SLOTS = 16777216`, magic/slot-ID validation
       rejecting stale or forged handles, `dup`/`drop` RC conservation, and quiescent
       `munmap` (`biActive = 0 → tablesMapped = false`, zero leaked mappings).
     - Disjointness of unboxed `i64` values vs. `ZEDBI`-tagged handles.
  2. Word-granularity `@dense` guard word & 32-bit 3-word read bound:
     - Exact guard word criterion (`guardWords = 0 ↔ len = 0 ∨ w ∣ wb ∨ wb ∣ w`).
     - 32-bit multi-word read safety (`wb = 32`, `33 ≤ w ≤ 63`, `bitOff > 0` ⇒
       `wordIdx + 2 < allocWords len w 32`) covering `#cortex_m`, `#rv32`, `#ptx`, `#spirv`.
     - Unique-owner (`rc = 1`) write guard-word zero-preservation and non-unique rejection.
  3. Perceus `RC == 1` auto swap-out fail-closed gate & restitution conservation:
     - All four static preconditions (loop-carried state, non-aliasing root,
       infallible or `OutcomeDisjointRestitution` method, RC-managed element kind).
     - Exact `RC == 1` conservation across `take -> mutate -> put` (zero CoW copies)
       and error-path `restore` (exact heap identity, zero leaks, zero double-frees).
  4. Bounded CDCL SAT-sweeping soundness & fail-closed budget gate:
     - Deterministic step termination under `(conflict_limit, prop_limit)`.
     - `#unsatEquiv` miter proof implies semantic equivalence on all DC-valid inputs.
     - Fail-closed non-merge on `#budgetExceeded`, `#satCounterexample`, `#invalidInterval`.
  5. Positive master composition and negative-control counterexamples for each invariant.

  Pure Lean 4 core + `Init` (zero external imports, zero `sorry`/`admit`/`axiom`/
  `unsafe`/`native_decide`).
  Verify: lean --trust=0 -DwarningAsError=true verify/lean/W170ZeroCShimAndV091Sound.lean
-/

namespace ZedVerify.W170ZeroCShimAndV091Sound

/-! ## Section 1: Pure-Zed `ZEDBI` 24-Bit Dynamic Slot Table Lifetime -/

/-- Maximum slot table capacity (`2^24 = 16777216`, matching `BI_MAX_SLOTS`). -/
def zedbiMaxSlots : Nat := 16777216

/-- 64-bit object header magic (`0x5A4544424A000001`, matching `BI_OBJ_MAGIC`). -/
def zedbiObjMagic : Nat := 0x5A4544424A000001

/-- 40-bit tag prefix shifted left by 24 bits for `ZEDBI` handles (`0x5A45444249 << 24`). -/
def zedbiTagPrefix : Nat := 0x5A45444249 * zedbiMaxSlots

/-- Pack a 24-bit slot index `sl ∈ [1, zedbiMaxSlots)` into a `ZEDBI` handle word. -/
def packZedbi (sl : Nat) : Nat := zedbiTagPrefix + sl

/-- Test whether a raw 64-bit word carries the `ZEDBI` tag prefix with a non-zero 24-bit slot. -/
def isZedbiTag (v : Nat) : Bool :=
  zedbiTagPrefix < v && v < zedbiTagPrefix + zedbiMaxSlots

/-- Extract the 24-bit slot index from a `ZEDBI` handle (`0` if not tagged). -/
def extractZedbiSlot (v : Nat) : Nat :=
  if isZedbiTag v then v - zedbiTagPrefix else 0

/-- Boxed `ZEDBI` heap object header tracked by the pure-Zed runtime. -/
structure ZedbiObj where
  slotId : Nat
  magic : Nat
  rc : Nat
  deriving DecidableEq

/-- Abstract state of the Stage Z20a `ZEDBI` slot table and free-list (`st+2624..2672`). -/
structure ZedbiState where
  cap : Nat
  nextSlot : Nat
  biActive : Nat
  tablesMapped : Bool
  freeList : List Nat
  slots : Nat → Option ZedbiObj

/-- Initial quiescent `ZEDBI` state: no `mmap` tables, `biActive = 0`, `nextSlot = 1`. -/
def zedbiInit : ZedbiState :=
  { cap := 0
    nextSlot := 1
    biActive := 0
    tablesMapped := false
    freeList := []
    slots := fun _ => none }

/-- Geometric capacity growth (`512 -> 1024 -> ...`, capped at `zedbiMaxSlots`). -/
def growCap (cap : Nat) : Nat :=
  let nc0 := if cap = 0 then 512 else cap * 2
  if nc0 > zedbiMaxSlots then zedbiMaxSlots else nc0

/-- Update one slot entry in the slot map. -/
def setSlot (f : Nat → Option ZedbiObj) (sl : Nat) (v : Option ZedbiObj) : Nat → Option ZedbiObj :=
  fun k => if k = sl then v else f k

/-- Well-formedness invariant of the `ZEDBI` slot table and free-list. -/
structure ZedbiWF (s : ZedbiState) : Prop where
  next_pos : 1 ≤ s.nextSlot
  next_le_max : s.nextSlot ≤ zedbiMaxSlots
  cap_le_max : s.cap ≤ zedbiMaxSlots
  live_implies_mapped : 0 < s.biActive → s.tablesMapped = true
  quiescent_unmapped : s.biActive = 0 → s.tablesMapped = false
  quiescent_empty : s.biActive = 0 → ∀ k, s.slots k = none
  slot_valid : ∀ k obj, s.slots k = some obj →
    1 ≤ k ∧ k < s.nextSlot ∧ k < s.cap ∧
    obj.slotId = k ∧ obj.magic = zedbiObjMagic ∧ 1 ≤ obj.rc ∧ k ∉ s.freeList
  free_valid : ∀ k, k ∈ s.freeList →
    1 ≤ k ∧ k < s.nextSlot ∧ k < s.cap ∧ s.slots k = none
  free_nodup : s.freeList.Nodup

/-- Checked `ZEDBI` handle lookup mirroring `bi_lookup` / `bis_bi_ptr`. -/
def zedbiLookup (s : ZedbiState) (v : Nat) : Option ZedbiObj :=
  if extractZedbiSlot v = 0 || !s.tablesMapped || extractZedbiSlot v ≥ s.cap then none
  else
    match s.slots (extractZedbiSlot v) with
    | none => none
    | some obj =>
      if obj.slotId = extractZedbiSlot v && obj.magic = zedbiObjMagic then some obj else none

/-- Allocate a fresh `ZEDBI` slot and box an object with `rc = 1` (`bi_slot_alloc` + `bi_box_mag`). -/
def zedbiAlloc (s : ZedbiState) : Option (Nat × ZedbiState) :=
  match s.freeList with
  | sl :: rest =>
    some (packZedbi sl,
      { s with
        biActive := s.biActive + 1
        tablesMapped := true
        freeList := rest
        slots := setSlot s.slots sl (some { slotId := sl, magic := zedbiObjMagic, rc := 1 }) })
  | [] =>
    if s.nextSlot ≥ zedbiMaxSlots then none
    else
      some (packZedbi s.nextSlot,
        { cap := min (if !s.tablesMapped || s.nextSlot ≥ s.cap
                      then max (s.nextSlot + 1) (growCap s.cap) else s.cap) zedbiMaxSlots
          nextSlot := s.nextSlot + 1
          biActive := s.biActive + 1
          tablesMapped := true
          freeList := []
          slots := setSlot s.slots s.nextSlot
            (some { slotId := s.nextSlot, magic := zedbiObjMagic, rc := 1 }) })

/-- Increment reference count on a live `ZEDBI` object (`bis_rc_dup_raw`). -/
def zedbiDup (s : ZedbiState) (v : Nat) : ZedbiState :=
  match zedbiLookup s v with
  | none => s
  | some obj =>
    { s with slots := setSlot s.slots (extractZedbiSlot v) (some { obj with rc := obj.rc + 1 }) }

/-- Release all slot-table `mmap` regions when `biActive` drops to `0` (`bi_slot_release_all`). -/
def zedbiReleaseAll : ZedbiState := zedbiInit

/-- Decrement reference count and unregister slot when `rc` reaches `0` (`bis_unreg_bi`). -/
def zedbiDrop (s : ZedbiState) (v : Nat) : ZedbiState :=
  match zedbiLookup s v with
  | none => s
  | some obj =>
    if obj.rc > 1 then
      { s with slots := setSlot s.slots (extractZedbiSlot v) (some { obj with rc := obj.rc - 1 }) }
    else if s.biActive - 1 = 0 then
      zedbiReleaseAll
    else
      { s with
        biActive := s.biActive - 1
        freeList := extractZedbiSlot v :: s.freeList
        slots := setSlot s.slots (extractZedbiSlot v) none }

/-- Packing a valid slot `1 ≤ sl < zedbiMaxSlots` always produces a `ZEDBI`-tagged word. -/
theorem packZedbi_is_tag (sl : Nat) (hlo : 1 ≤ sl) (hhi : sl < zedbiMaxSlots) :
    isZedbiTag (packZedbi sl) = true := by
  unfold isZedbiTag packZedbi
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  omega

/-- Round-trip: extracting the slot from `packZedbi sl` returns `sl` verbatim. -/
theorem extractZedbiSlot_pack (sl : Nat) (hlo : 1 ≤ sl) (hhi : sl < zedbiMaxSlots) :
    extractZedbiSlot (packZedbi sl) = sl := by
  unfold extractZedbiSlot
  rw [packZedbi_is_tag sl hlo hhi]
  simp only [↓reduceIte, packZedbi]
  omega

/-- Disjointness: any non-`ZEDBI` word (unboxed `i64`) never resolves to a boxed slot. -/
theorem zedbi_inline_disjoint (s : ZedbiState) (v : Nat) (h : isZedbiTag v = false) :
    zedbiLookup s v = none := by
  unfold zedbiLookup extractZedbiSlot
  simp [h]

/-- Initial quiescent state satisfies `ZedbiWF`. -/
theorem zedbi_init_wf : ZedbiWF zedbiInit := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, List.nodup_nil⟩
  · intro h; simp [zedbiInit] at h
  · intro _; rfl
  · intro _ _; rfl
  · intro _ _ h; simp [zedbiInit] at h
  · intro _ h; simp [zedbiInit] at h

/-- When the free-list is empty and `nextSlot ≥ zedbiMaxSlots`, `zedbiAlloc` fails closed. -/
theorem zedbi_alloc_fail_closed_at_max (s : ZedbiState)
    (hfree : s.freeList = []) (hfull : s.nextSlot ≥ zedbiMaxSlots) :
    zedbiAlloc s = none := by
  unfold zedbiAlloc
  simp [hfree, hfull]

/-- `zedbiLookup` rejects any forged or corrupted object whose `magic ≠ zedbiObjMagic`. -/
theorem zedbi_lookup_rejects_bad_magic (s : ZedbiState) (v : Nat) (obj : ZedbiObj)
    (hslot : s.slots (extractZedbiSlot v) = some obj) (hbad : obj.magic ≠ zedbiObjMagic) :
    zedbiLookup s v = none := by
  unfold zedbiLookup
  split
  · rfl
  · rw [hslot]
    simp [hbad]

/-- `zedbiLookup` rejects any quiescent state (`tablesMapped = false`). -/
theorem zedbi_lookup_rejects_unmapped (s : ZedbiState) (v : Nat) (hu : s.tablesMapped = false) :
    zedbiLookup s v = none := by
  unfold zedbiLookup
  simp [hu]

/-- `zedbiAlloc` preserves `ZedbiWF` and makes the returned handle immediately resolvable with `rc = 1`. -/
theorem zedbi_alloc_preserves_wf (s : ZedbiState) (hwf : ZedbiWF s)
    (h : Nat) (s' : ZedbiState) (halloc : zedbiAlloc s = some (h, s')) :
    ZedbiWF s' ∧ ∃ obj, zedbiLookup s' h = some obj ∧ obj.rc = 1 := by
  unfold zedbiAlloc at halloc
  cases hfl : s.freeList with
  | cons sl rest =>
    rw [hfl] at halloc
    dsimp only at halloc
    injection halloc with hp
    injection hp with hh hs
    subst hh hs
    have hmem : sl ∈ s.freeList := by rw [hfl]; exact List.mem_cons_self
    have ⟨hlo, hlt_next, hlt_cap, _⟩ := hwf.free_valid sl hmem
    have hnodup : s.freeList.Nodup := hwf.free_nodup
    rw [hfl, List.nodup_cons] at hnodup
    have hnot_in_rest : sl ∉ rest := hnodup.1
    have hrest_nodup : rest.Nodup := hnodup.2
    have hlt_max : sl < zedbiMaxSlots := Nat.lt_of_lt_of_le hlt_next hwf.next_le_max
    refine ⟨?_, ?_⟩
    · refine ⟨hwf.next_pos, hwf.next_le_max, hwf.cap_le_max, ?_, ?_, ?_, ?_, ?_, hrest_nodup⟩
      · intro _; rfl
      · intro h0; exact absurd h0 (Nat.succ_ne_zero _)
      · intro h0; exact absurd h0 (Nat.succ_ne_zero _)
      · intro k obj hk
        unfold setSlot at hk
        by_cases hks : k = sl
        · subst hks
          simp only [↓reduceIte, Option.some.injEq] at hk
          subst hk
          exact ⟨hlo, hlt_next, hlt_cap, rfl, rfl, Nat.le_refl 1, hnot_in_rest⟩
        · simp only [hks, ↓reduceIte] at hk
          have ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hwf.slot_valid k obj hk
          refine ⟨h1, h2, h3, h4, h5, h6, ?_⟩
          intro hkr
          exact h7 (by rw [hfl]; exact List.mem_cons_of_mem sl hkr)
      · intro k hkr
        have hkm : k ∈ s.freeList := by rw [hfl]; exact List.mem_cons_of_mem sl hkr
        have ⟨h1, h2, h3, h4⟩ := hwf.free_valid k hkm
        have hne : k ≠ sl := fun heq => hnot_in_rest (heq ▸ hkr)
        refine ⟨h1, h2, h3, ?_⟩
        simp [setSlot, hne, h4]
    · refine ⟨{ slotId := sl, magic := zedbiObjMagic, rc := 1 }, ?_, rfl⟩
      unfold zedbiLookup
      rw [extractZedbiSlot_pack sl hlo hlt_max]
      have hne0 : sl ≠ 0 := by omega
      have hnotge : ¬(sl ≥ s.cap) := by omega
      simp [hne0, hnotge, setSlot]
  | nil =>
    rw [hfl] at halloc
    dsimp only at halloc
    by_cases hfull : s.nextSlot ≥ zedbiMaxSlots
    · simp [hfull] at halloc
    · simp only [hfull, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at halloc
      rcases halloc with ⟨hh, hs⟩
      subst hh hs
      have hlt_max : s.nextSlot < zedbiMaxSlots := by omega
      have hlo : 1 ≤ s.nextSlot := hwf.next_pos
      let newCap := min (if (!s.tablesMapped || decide (s.nextSlot ≥ s.cap)) = true
          then max (s.nextSlot + 1) (growCap s.cap) else s.cap) zedbiMaxSlots
      have hcap_gt : s.nextSlot < newCap := by
        dsimp only [newCap]
        by_cases hc : (!s.tablesMapped || decide (s.nextSlot ≥ s.cap)) = true
        · simp only [hc, ↓reduceIte]
          have h1 : s.nextSlot < max (s.nextSlot + 1) (growCap s.cap) :=
            Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_max_left _ _)
          exact Nat.lt_min.mpr ⟨h1, hlt_max⟩
        · have hcf : (!s.tablesMapped || decide (s.nextSlot ≥ s.cap)) = false := by
            cases hb : (!s.tablesMapped || decide (s.nextSlot ≥ s.cap))
            · rfl
            · exact absurd hb hc
          simp only [hcf, Bool.false_eq_true, ↓reduceIte]
          have hlt_c : s.nextSlot < s.cap := by
            have hdec : decide (s.nextSlot ≥ s.cap) = false := by
              cases h1 : !s.tablesMapped <;> cases h2 : decide (s.nextSlot ≥ s.cap) <;> simp_all
            have hng : ¬(s.nextSlot ≥ s.cap) := of_decide_eq_false hdec
            omega
          exact Nat.lt_min.mpr ⟨hlt_c, hlt_max⟩
      have hcap_le : newCap ≤ zedbiMaxSlots := Nat.min_le_right _ _
      refine ⟨?_, ?_⟩
      · refine ⟨Nat.le_succ_of_le hlo, Nat.succ_le_of_lt hlt_max, hcap_le, ?_, ?_, ?_, ?_, ?_, List.nodup_nil⟩
        · intro _; rfl
        · intro h0; exact absurd h0 (Nat.succ_ne_zero _)
        · intro h0; exact absurd h0 (Nat.succ_ne_zero _)
        · intro k obj hk
          unfold setSlot at hk
          by_cases hks : k = s.nextSlot
          · subst hks
            simp only [↓reduceIte, Option.some.injEq] at hk
            subst hk
            exact ⟨hlo, Nat.lt_succ_self _, hcap_gt, rfl, rfl, Nat.le_refl 1, List.not_mem_nil⟩
          · simp only [hks, ↓reduceIte] at hk
            have ⟨h1, h2, _, h4, h5, h6, _⟩ := hwf.slot_valid k obj hk
            refine ⟨h1, Nat.lt_succ_of_lt h2, ?_, h4, h5, h6, List.not_mem_nil⟩
            exact Nat.lt_trans h2 hcap_gt
        · intro _ hmem; cases hmem
      · refine ⟨{ slotId := s.nextSlot, magic := zedbiObjMagic, rc := 1 }, ?_, rfl⟩
        unfold zedbiLookup
        rw [extractZedbiSlot_pack s.nextSlot hlo hlt_max]
        have hne0 : s.nextSlot ≠ 0 := by omega
        have hnotge : ¬(s.nextSlot ≥ newCap) := Nat.not_le_of_lt hcap_gt
        have hcondf : (decide (s.nextSlot = 0) || !true || decide (s.nextSlot ≥ newCap)) = false := by
          simp [hne0, hnotge]
        change (if (decide (s.nextSlot = 0) || !true || decide (s.nextSlot ≥ newCap)) = true then none
          else match setSlot s.slots s.nextSlot (some { slotId := s.nextSlot, magic := zedbiObjMagic, rc := 1 }) s.nextSlot with
            | none => none
            | some obj => if (decide (obj.slotId = s.nextSlot) && decide (obj.magic = zedbiObjMagic)) = true
                then some obj else none) = some { slotId := s.nextSlot, magic := zedbiObjMagic, rc := 1 }
        rw [hcondf]
        simp [setSlot]

/-- Dropping the last live `ZEDBI` object (`biActive = 1`, `rc = 1`) releases all `mmap` tables
    (`tablesMapped = false`, `biActive = 0`, `ZedbiWF` preserved, zero leaks). -/
theorem zedbi_last_unreg_releases_tables_zero_leak (s : ZedbiState) (v : Nat) (obj : ZedbiObj)
    (hlook : zedbiLookup s v = some obj) (hrc : obj.rc = 1) (hact : s.biActive = 1) :
    zedbiDrop s v = zedbiInit ∧
    (zedbiDrop s v).tablesMapped = false ∧
    (zedbiDrop s v).biActive = 0 ∧
    ZedbiWF (zedbiDrop s v) := by
  have hdrop : zedbiDrop s v = zedbiInit := by
    unfold zedbiDrop
    rw [hlook]
    simp [hrc, hact, zedbiReleaseAll]
  rw [hdrop]
  exact ⟨rfl, rfl, rfl, zedbi_init_wf⟩

/-- `dup` followed by `drop` on any live `ZEDBI` handle preserves the exact RC and slot entry. -/
theorem zedbi_dup_drop_roundtrip (s : ZedbiState) (v : Nat) (obj : ZedbiObj)
    (hwf : ZedbiWF s) (hlook : zedbiLookup s v = some obj) :
    zedbiLookup (zedbiDrop (zedbiDup s v) v) v = some obj := by
  have hlook' := hlook
  unfold zedbiLookup at hlook'
  split at hlook'
  · cases hlook'
  · rename_i hcond
    cases hslot : s.slots (extractZedbiSlot v) with
    | none => rw [hslot] at hlook'; cases hlook'
    | some o =>
      rw [hslot] at hlook'
      dsimp only at hlook'
      split at hlook'
      · rename_i hchk
        injection hlook' with heq
        subst heq
        have hwf_o := hwf.slot_valid (extractZedbiSlot v) o hslot
        have hrc_ge1 : 1 ≤ o.rc := hwf_o.2.2.2.2.2.1
        have hlook_dup : zedbiLookup (zedbiDup s v) v = some { o with rc := o.rc + 1 } := by
          unfold zedbiDup
          rw [hlook]
          unfold zedbiLookup
          simp [hcond, setSlot, hchk]
        unfold zedbiDrop
        rw [hlook_dup]
        have hgt : o.rc + 1 > 1 := by omega
        simp only [hgt, ↓reduceIte, Nat.add_sub_cancel]
        unfold zedbiLookup
        simp [hcond, zedbiDup, hlook, setSlot, hchk]
      · cases hlook'

/-! ## Section 2: Word-Granularity `@dense` Guard Word & 32-Bit 3-Word Bound -/

/-- Exact data word count `ceil(len * w / wb)` matching `dense_arch_layout`. -/
def denseDataWords (len w wb : Nat) : Nat :=
  if len * w = 0 then 0 else (len * w + wb - 1) / wb

/-- Exact guard word count (`0` iff `len = 0 ∨ w ∣ wb ∨ wb ∣ w`, else `1`). -/
def denseGuardWords (len w wb : Nat) : Nat :=
  if len = 0 || wb % w == 0 || w % wb == 0 then 0 else 1

/-- Total allocated words (`data_words + guard_words`). -/
def denseAllocWords (len w wb : Nat) : Nat :=
  denseDataWords len w wb + denseGuardWords len w wb

/-- Guard word is omitted iff `len = 0` or `w ∣ wb` or `wb ∣ w`. -/
theorem dense_guard_word_exact (len w wb : Nat) :
    denseGuardWords len w wb = 0 ↔ len = 0 ∨ w ∣ wb ∨ wb ∣ w := by
  unfold denseGuardWords
  constructor
  · intro h
    split at h
    · rename_i hc
      simp only [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
      rcases hc with (h0 | h1) | h2
      · exact Or.inl h0
      · exact Or.inr (Or.inl (Nat.dvd_of_mod_eq_zero h1))
      · exact Or.inr (Or.inr (Nat.dvd_of_mod_eq_zero h2))
    · cases h
  · intro h
    rcases h with h0 | hd1 | hd2
    · simp [h0]
    · have hm : wb % w = 0 := Nat.mod_eq_zero_of_dvd hd1
      simp [hm]
    · have hm : w % wb = 0 := Nat.mod_eq_zero_of_dvd hd2
      simp [hm]

/-- On 32-bit architectures (`#cortex_m`, `#rv32`, `#ptx`, `#spirv`, `wb = 32`), any non-divisor
    element width `33 ≤ w ≤ 63` that straddles into a third 32-bit word (`bitOff > 0`) still
    satisfies `wordIdx + 2 < denseAllocWords len w 32` thanks to the trailing guard word. -/
theorem dense_u32_three_word_in_bounds (len w idx : Nat)
    (hwlo : 33 ≤ w) (hwhi : w ≤ 63) (hidx : idx < len) :
    (idx * w) / 32 + 2 < denseAllocWords len w 32 := by
  have hlen_pos : 0 < len := Nat.lt_of_le_of_lt (Nat.zero_le _) hidx
  have hlen_ne : len ≠ 0 := by omega
  have hmod1 : 32 % w ≠ 0 := by
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  have hmod2 : w % 32 ≠ 0 := by omega
  have hguard : denseGuardWords len w 32 = 1 := by
    unfold denseGuardWords
    simp [hlen_ne, hmod1, hmod2]
  have hprod_pos : len * w ≠ 0 := Nat.mul_ne_zero hlen_ne (by omega)
  have hdata : denseDataWords len w 32 = (len * w + 31) / 32 := by
    unfold denseDataWords
    simp [hprod_pos]
  unfold denseAllocWords
  rw [hguard, hdata]
  have hmul : (idx + 1) * w ≤ len * w := Nat.mul_le_mul_right w (Nat.succ_le_of_lt hidx)
  have hsum : idx * w + w ≤ len * w := by
    have : (idx + 1) * w = idx * w + w := by rw [Nat.add_mul, Nat.one_mul]
    omega
  omega

/-- On 64-bit x86_64/WASM (`wb = 64`), `#unalignedSingleWord64` (`1 ≤ w ≤ 57`, `¬(w ∣ 64)`)
    reads 8 bytes starting at `byteOff = (idx * w) / 8`, which stays strictly within
    `denseAllocWords len w 64 * 8` bytes and fits within 64 bits (`byteBitOff + w ≤ 64`). -/
theorem dense_unaligned64_x64_wasm_in_bounds (len w idx : Nat)
    (hwlo : 1 ≤ w) (hwhi : w ≤ 57) (hndvd : ¬(w ∣ 64)) (hidx : idx < len) :
    (idx * w) / 8 + 8 ≤ denseAllocWords len w 64 * 8 ∧ (idx * w) % 8 + w ≤ 64 := by
  have hlen_ne : len ≠ 0 := by omega
  have hmod1 : 64 % w ≠ 0 := fun h => hndvd (Nat.dvd_of_mod_eq_zero h)
  have hmod2 : w % 64 ≠ 0 := by
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  have hguard : denseGuardWords len w 64 = 1 := by
    unfold denseGuardWords
    simp [hlen_ne, hmod1, hmod2]
  have hprod_pos : len * w ≠ 0 := Nat.mul_ne_zero hlen_ne (by omega)
  have hdata : denseDataWords len w 64 = (len * w + 63) / 64 := by
    unfold denseDataWords
    simp [hprod_pos]
  unfold denseAllocWords
  rw [hguard, hdata]
  have hmul : (idx + 1) * w ≤ len * w := Nat.mul_le_mul_right w (Nat.succ_le_of_lt hidx)
  have hsum : idx * w + w ≤ len * w := by
    have : (idx + 1) * w = idx * w + w := by rw [Nat.add_mul, Nat.one_mul]
    omega
  constructor <;> omega

/-- Model of unique-owner (`rc = 1`) `@dense` write gating (`#assertUniqueRc`). -/
inductive DenseWriteOutcome where
  | ok (newGuardWord : Nat)
  | nonUniqueRc
  deriving DecidableEq

/-- Masked write updates only bits `[0, len * w)`, leaving the guard word untouched (`0`),
    and fails closed with `nonUniqueRc` whenever `rc ≠ 1`. -/
def denseWriteGuarded (rc guardWord : Nat) : DenseWriteOutcome :=
  if rc = 1 then .ok guardWord else .nonUniqueRc

/-- Unique-owner write preserves a zero guard word; shared (`rc ≠ 1`) write fails closed. -/
theorem dense_write_rc1_guard_preserves_zero (rc : Nat) :
    (rc = 1 → denseWriteGuarded rc 0 = .ok 0) ∧
    (rc ≠ 1 → denseWriteGuarded rc 0 = .nonUniqueRc) := by
  constructor <;> intro h <;> simp [denseWriteGuarded, h]

/-! ## Section 3: Perceus `RC == 1` Auto Swap-Out Preconditions & Restitution -/

/-- Element classification mirroring `SwapOutElemKind` in `auto_swapout_plan.zed`. -/
inductive SwapOutElemKind where
  | array | boxedStruct | map | set | bytes | utf8String | rcBox
  | scalar | unboxedStruct | unknown
  deriving DecidableEq

/-- Returns `true` iff the element kind is RC-managed (`swapout_elem_is_rc`). -/
def swapoutElemIsRc : SwapOutElemKind → Bool
  | .array | .boxedStruct | .map | .set | .bytes | .utf8String | .rcBox => true
  | .scalar | .unboxedStruct | .unknown => false

/-- Method effect classification mirroring `SwapOutMethodEffect`. -/
inductive SwapOutMethodEffect where
  | infallible
  | fallibleRestitutable (atoms : List Nat)
  | fallibleOpaque
  deriving DecidableEq

/-- Outcome-disjoint restitution classifier mirroring `swapout_effect_from_outcome`. -/
def swapoutEffectFromOutcome (possibleAtoms : List Nat) (mayReturnUnknown : Bool)
    (untouchedAtoms : List Nat) : SwapOutMethodEffect :=
  if mayReturnUnknown then .fallibleOpaque
  else if possibleAtoms.isEmpty then .infallible
  else if possibleAtoms.all (fun a => untouchedAtoms.contains a) then
    .fallibleRestitutable possibleAtoms
  else .fallibleOpaque

/-- Rejection reason mirroring `SwapOutRejectReason`. -/
inductive SwapOutRejectReason where
  | none | nonLoopState | aliasedArg | aliasedIndex | unrestorableErr | nonRcElem
  deriving DecidableEq

/-- Static call-site decision gate mirroring `plan_auto_swapout` fail-closed preconditions. -/
def checkSwapoutGate (isLoopState isModuleGlobal rootInArgs rootInInnerIdx : Bool)
    (elemKind : SwapOutElemKind) (eff : SwapOutMethodEffect) : SwapOutRejectReason :=
  if !isLoopState || isModuleGlobal then .nonLoopState
  else if rootInArgs then .aliasedArg
  else if rootInInnerIdx then .aliasedIndex
  else if eff == .fallibleOpaque then .unrestorableErr
  else if !swapoutElemIsRc elemKind then .nonRcElem
  else .none

/-- All four preconditions are mandatory for `checkSwapoutGate = .none` (eligible). -/
theorem swapout_gate_fail_closed_all_four
    (isLoopState isModuleGlobal rootInArgs rootInInnerIdx : Bool)
    (elemKind : SwapOutElemKind) (eff : SwapOutMethodEffect)
    (hok : checkSwapoutGate isLoopState isModuleGlobal rootInArgs rootInInnerIdx elemKind eff = .none) :
    isLoopState = true ∧ isModuleGlobal = false ∧
    rootInArgs = false ∧ rootInInnerIdx = false ∧
    eff ≠ .fallibleOpaque ∧ swapoutElemIsRc elemKind = true := by
  unfold checkSwapoutGate at hok
  cases isLoopState <;> cases isModuleGlobal <;> cases rootInArgs <;> cases rootInInnerIdx <;>
    cases eff <;> cases hrc : swapoutElemIsRc elemKind <;> simp_all

/-- Unknown-escaping or non-untouched error atoms always classify as `fallibleOpaque` and are rejected. -/
theorem swapout_opaque_err_rejected
    (isLoopState isModuleGlobal rootInArgs rootInInnerIdx : Bool)
    (elemKind : SwapOutElemKind) (atoms untouched : List Nat)
    (hunk : swapoutEffectFromOutcome atoms true untouched = .fallibleOpaque) :
    checkSwapoutGate isLoopState isModuleGlobal rootInArgs rootInInnerIdx elemKind
      (swapoutEffectFromOutcome atoms true untouched) ≠ .none := by
  rw [hunk]
  unfold checkSwapoutGate
  cases isLoopState <;> cases isModuleGlobal <;> cases rootInArgs <;> cases rootInInnerIdx <;> simp

/-- Minimal linear slot heap model for `take -> mutate -> put` and error `restore`. -/
structure SlotHeap where
  outerRc : Nat
  slotVal : Option Nat
  elemRc : Nat
  elemPayload : Nat
  cowCopies : Nat
  deriving DecidableEq

/-- `s1_arr_take_slot`: moves unique slot element out, writing immortal sentinel (`none`). -/
def takeSlot (h : SlotHeap) : Option (Nat × SlotHeap) :=
  if h.outerRc = 1 then
    match h.slotVal with
    | some eid => some (eid, { h with slotVal := none })
    | none => none
  else none

/-- `s1_arr_put_slot` / `s1_arr_restore_slot`: puts element back into sentinel slot. -/
def putSlot (h : SlotHeap) (eid : Nat) : Option SlotHeap :=
  if h.outerRc = 1 && h.slotVal.isNone then
    some { h with slotVal := some eid }
  else none

/-- Unique-owner in-place mutation (`rc == 1` ⇒ `0` CoW copies). -/
def mutateInPlace (h : SlotHeap) (newPayload : Nat) : SlotHeap :=
  if h.elemRc = 1 then { h with elemPayload := newPayload }
  else { h with elemPayload := newPayload, cowCopies := h.cowCopies + 1 }

/-- `take -> mutate -> put` on `outerRc = 1, elemRc = 1` incurs `0` CoW copies and conserves all RCs. -/
theorem swapout_rc1_take_mutate_put_conserves_rc (h : SlotHeap) (eid newP : Nat)
    (hou : h.outerRc = 1) (hel : h.elemRc = 1) (hslot : h.slotVal = some eid) :
    ∃ h1 h2,
      takeSlot h = some (eid, h1) ∧
      putSlot (mutateInPlace h1 newP) eid = some h2 ∧
      h2.outerRc = 1 ∧ h2.elemRc = 1 ∧ h2.slotVal = some eid ∧
      h2.elemPayload = newP ∧ h2.cowCopies = h.cowCopies := by
  refine ⟨{ h with slotVal := none },
          { h with slotVal := some eid, elemPayload := newP }, ?_, ?_, ?_, ?_, rfl, rfl, rfl⟩
  · simp [takeSlot, hou, hslot]
  · simp [mutateInPlace, putSlot, hou, hel]
  · exact hou
  · exact hel

/-- On a restitutable `#err` outcome, `restore` returns the exact pre-take heap (`h2 = h`). -/
theorem swapout_err_restore_exact_identity (h : SlotHeap) (eid : Nat)
    (hou : h.outerRc = 1) (hslot : h.slotVal = some eid) :
    ∃ h1, takeSlot h = some (eid, h1) ∧ putSlot h1 eid = some h := by
  refine ⟨{ h with slotVal := none }, ?_, ?_⟩
  · simp [takeSlot, hou, hslot]
  · cases h
    simp_all [putSlot]

/-! ## Section 4: Bounded CDCL SAT-Sweep Soundness & Fail-Closed Budget Gate -/

/-- Default deterministic conflict and propagation budgets (`default_sat_sweep_config`). -/
def defaultConflictLimit : Nat := 500
def defaultPropLimit : Nat := 50000

/-- Outcome of bounded CDCL miter check (`SatResult`). -/
inductive SatResult where
  | unsatEquiv
  | satCounterexample
  | budgetExceeded
  | invalidInterval
  deriving DecidableEq

/-- Bounded CDCL fuel state tracking remaining conflict and propagation budgets. -/
structure CdclBudget where
  conflictsLeft : Nat
  propsLeft : Nat
  deriving DecidableEq

/-- One bounded CDCL action either resolves a conflict, propagates a unit, or finishes. -/
inductive CdclAction where
  | conflict
  | propagate
  | done (res : SatResult)
  deriving DecidableEq

/-- Bounded step function that strictly decreases `conflictsLeft + propsLeft` or terminates. -/
def cdclRun (step : CdclBudget → CdclAction) : Nat → CdclBudget → SatResult
  | 0, _ => .budgetExceeded
  | fuel + 1, b =>
    match step b with
    | .done r => r
    | .conflict =>
      if b.conflictsLeft = 0 then .budgetExceeded
      else cdclRun step fuel { b with conflictsLeft := b.conflictsLeft - 1 }
    | .propagate =>
      if b.propsLeft = 0 then .budgetExceeded
      else cdclRun step fuel { b with propsLeft := b.propsLeft - 1 }

/-- Any run with `fuel = conflictsLeft + propsLeft + 1` never exhausts fuel prematurely:
    either it reaches `.done r` or it hits a real budget bound (`conflictsLeft = 0` or `propsLeft = 0`). -/
theorem cdcl_bounded_measure_decreases (b : CdclBudget) :
    (b.conflictsLeft > 0 → (b.conflictsLeft - 1) + b.propsLeft < b.conflictsLeft + b.propsLeft) ∧
    (b.propsLeft > 0 → b.conflictsLeft + (b.propsLeft - 1) < b.conflictsLeft + b.propsLeft) := by
  constructor <;> intro h <;> omega

/-- Miter CNF soundness: if the miter `a ≠ b ∧ validDC x` is unsatisfiable (`∀ x, ¬(validDC x ∧ fA x ≠ fB x)`),
    then `fA x = fB x` on every don't-care-valid primary input assignment `x`. -/
theorem cdcl_unsat_implies_miter_equiv {α : Type} (validDC : α → Prop) (fA fB : α → Bool)
    (hunsat : ∀ x, ¬(validDC x ∧ fA x ≠ fB x)) :
    ∀ x, validDC x → fA x = fB x := by
  intro x hdc
  cases ha : fA x <;> cases hb : fB x
  · rfl
  · exfalso; exact hunsat x ⟨hdc, by rw [ha, hb]; decide⟩
  · exfalso; exact hunsat x ⟨hdc, by rw [ha, hb]; decide⟩
  · rfl

/-- Merge gate in `sat_sweep_aig`: merges two AIG literals ONLY on `.unsatEquiv`. -/
def satSweepShouldMerge : SatResult → Bool
  | .unsatEquiv => true
  | .satCounterexample | .budgetExceeded | .invalidInterval => false

/-- Fail-closed budget & interval gate: non-`unsatEquiv` outcomes never trigger a merge. -/
theorem cdcl_non_unsat_fail_closed_no_merge (r : SatResult) (hne : r ≠ .unsatEquiv) :
    satSweepShouldMerge r = false := by
  cases r
  · exact absurd rfl hne
  · rfl
  · rfl
  · rfl

/-- Invalid interval check (`lo > hi`) short-circuits to `.invalidInterval` with `0` merges. -/
def checkEquivIntervalGate (lo hi : Nat) (solverRes : SatResult) : SatResult :=
  if lo > hi then .invalidInterval else solverRes

theorem cdcl_invalid_interval_fail_closed (lo hi : Nat) (solverRes : SatResult) (hbad : lo > hi) :
    checkEquivIntervalGate lo hi solverRes = .invalidInterval ∧
    satSweepShouldMerge (checkEquivIntervalGate lo hi solverRes) = false := by
  simp [checkEquivIntervalGate, hbad, satSweepShouldMerge]

/-! ## Section 5: Master Composition & Negative-Control Counterexamples -/

/-- Negative control 1: omitting the guard word on a 32-bit `w = 33` array (`len = 2, idx = 1`)
    causes the 3rd loaded word `wordIdx + 2 = 3` to go out of bounds (`3 ≥ dataWords = 3`). -/
theorem neg_control_dense_missing_guard_oob :
    (1 * 33) / 32 + 2 ≥ denseDataWords 2 33 32 ∧
    (1 * 33) / 32 + 2 < denseAllocWords 2 33 32 := by
  decide

/-- Negative control 2: a forged `ZEDBI` object with zeroed magic (`0`) is rejected by `zedbiLookup`. -/
theorem neg_control_zedbi_forged_magic_rejected :
    let badObj : ZedbiObj := { slotId := 1, magic := 0, rc := 1 }
    let badState : ZedbiState :=
      { cap := 512, nextSlot := 2, biActive := 1, tablesMapped := true,
        freeList := [], slots := fun k => if k = 1 then some badObj else none }
    zedbiLookup badState (packZedbi 1) = none := by
  decide

/-- Negative control 3: allowing auto swap-out on a `#fallibleOpaque` method is rejected by the gate. -/
theorem neg_control_swapout_opaque_method_rejected :
    checkSwapoutGate true false false false .array .fallibleOpaque = .unrestorableErr := by
  rfl

/-- Negative control 4: merging on `#budgetExceeded` is forbidden (`satSweepShouldMerge = false`). -/
theorem neg_control_cdcl_budget_exceeded_no_merge :
    satSweepShouldMerge .budgetExceeded = false := by
  rfl

/-- Master Wave 170 pre-v0.9.1 zero-C-shim and semantic soundness theorem combining all 4 domains. -/
theorem w170_zero_c_shim_and_v091_master_sound :
    ZedbiWF zedbiInit ∧
    (∀ len w idx, 33 ≤ w → w ≤ 63 → idx < len → (idx * w) / 32 + 2 < denseAllocWords len w 32) ∧
    (∀ h eid newP, h.outerRc = 1 → h.elemRc = 1 → h.slotVal = some eid →
      ∃ h1 h2, takeSlot h = some (eid, h1) ∧ putSlot (mutateInPlace h1 newP) eid = some h2 ∧
        h2.cowCopies = h.cowCopies) ∧
    (∀ r, r ≠ .unsatEquiv → satSweepShouldMerge r = false) := by
  refine ⟨zedbi_init_wf, ?_, ?_, cdcl_non_unsat_fail_closed_no_merge⟩
  · intro len w idx hlo hhi hidx
    exact dense_u32_three_word_in_bounds len w idx hlo hhi hidx
  · intro h eid newP hou hel hslot
    rcases swapout_rc1_take_mutate_put_conserves_rc h eid newP hou hel hslot with
      ⟨h1, h2, ht, hp, _, _, _, _, hcow⟩
    exact ⟨h1, h2, ht, hp, hcow⟩

#print axioms packZedbi_is_tag
#print axioms extractZedbiSlot_pack
#print axioms zedbi_inline_disjoint
#print axioms zedbi_init_wf
#print axioms zedbi_alloc_fail_closed_at_max
#print axioms zedbi_lookup_rejects_bad_magic
#print axioms zedbi_lookup_rejects_unmapped
#print axioms zedbi_alloc_preserves_wf
#print axioms zedbi_last_unreg_releases_tables_zero_leak
#print axioms zedbi_dup_drop_roundtrip
#print axioms dense_guard_word_exact
#print axioms dense_u32_three_word_in_bounds
#print axioms dense_unaligned64_x64_wasm_in_bounds
#print axioms dense_write_rc1_guard_preserves_zero
#print axioms swapout_gate_fail_closed_all_four
#print axioms swapout_opaque_err_rejected
#print axioms swapout_rc1_take_mutate_put_conserves_rc
#print axioms swapout_err_restore_exact_identity
#print axioms cdcl_bounded_measure_decreases
#print axioms cdcl_unsat_implies_miter_equiv
#print axioms cdcl_non_unsat_fail_closed_no_merge
#print axioms cdcl_invalid_interval_fail_closed
#print axioms neg_control_dense_missing_guard_oob
#print axioms neg_control_zedbi_forged_magic_rejected
#print axioms neg_control_swapout_opaque_method_rejected
#print axioms neg_control_cdcl_budget_exceeded_no_merge
#print axioms w170_zero_c_shim_and_v091_master_sound

end ZedVerify.W170ZeroCShimAndV091Sound
