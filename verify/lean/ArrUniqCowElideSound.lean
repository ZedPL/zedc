/-
  Zero-Trust Lean 4.36.0 Formal Soundness Proofs:
  Static Array Uniqueness (`rc == 1`) COW-Check Elision and Dominator-Tree
  Loop-Invariant `arr->data`/`arr->len` & Pure `s1_const_cache_get` Hoisting
  Repository: ZedPL/zedc (pure-Zed self-hosted compiler)
  Module: verify/lean/ArrUniqCowElideSound.lean
  Mirrors:
    - zed/selfhost/stage1_driver/rt_shim.c (`S1Arr`, `S1_RC_IMMORTAL`, `S1_KIND_ARR`,
      `S1_ARR_AUX_FLAT`, `S1_ARR_AUX_SHARED_COW`, `s1_const_cache_get`, `s1_const_cache_put`)
    - zed/selfhost/stage1_driver/ir_opt_licm_arr.zed (`optimize_arr_licm_func`, `inv`)
    - zed/selfhost/stage1_driver/ir_opt_licm_arr_dom.zed (`hoist_flat_chains`, `match_flat_chain`)
    - zed/backend/arm64_full/ump_elide.zed (`emit_arm64_cow_guard`, `elide_cow_check`)

  Complete zero-import (`Init` only), zero-trust (`--trust=0 -DwarningAsError=true`),
  kernel-checked formal proofs (zero `sorry`, zero `admit`, zero custom `axiom`,
  zero `unsafe`, zero `implemented_by`, zero `extern`, zero `partial`,
  zero `native_decide`, zero `Lean.ofReduceBool`) covering:

    Part 1 — Flat-Array Heap Model, Perceus Reference Counts & RC-Balance Conservation
      - `RcState` (`.live n` vs `.immortal` mirroring `S1_RC_IMMORTAL`)
      - `ArrHeader` (`rc`, `data`, `len`, `cap`, `sharedCow`, `flat`) & `DataBuf`
      - `Heap`, `HeapWF` (freshness, buffer validity, backing-buffer non-aliasing `BufDisjoint`,
        and const-cache well-formedness `ConstCacheWF`)
      - `rcDup`, `rcDrop`, `arrAlloc`, `listSet`
      - `liveRefCount` & `RcBalanced`: RC-balance conservation and `rcBalanced_unique_no_alias`

    Part 2 — Dynamic COW Semantics vs. Elided In-Place Update (`rc == 1`)
      - `arrGet`, `arrSetCow` (fast unique path vs slow COW clone path), `arrSetElided`
      - `arrPushCow` (modeling both in-place and reallocating push)
      - `arrSetCow_eq_arrSetElided_of_unique` (exact state-for-state equivalence)
      - `arrSetElided_preserves_wf`, `arrSetElided_preserves_arrs`,
        `arrSetElided_preserves_other_arr`, `arrSetElided_preserves_rcBalanced`
      - `arrSetCow_preserves_wf`, `arrSetCow_slow_preserves_alias_elems`

    Part 3 — Static Uniqueness Analysis & Soundness of Static COW-Check Elision
      - Stage-1 register IR `Stmt` (`allocArr`, `moveReg`, `dupReg`, `constCacheGet`,
        `arrGet`, `arrSet`, `dropReg`, `callExternal`)
      - Static uniqueness domain `UniqEnv`, transfer `stepUniq`, legality gate `checkCowElide`
      - Semantic uniqueness invariant `UniqSound` & register well-formedness `RegEnvWF`
      - `stepUniq_preserves_sound`, `static_cow_elision_step_sound`,
        `static_cow_elision_block_sound`

    Part 4 — CFG Dominator Tree, Loop-Invariant `arr->data`/`arr->len` & `s1_const_cache_get` Hoisting
      - Inductive CFG `Path`, semantic `Dominates`, reflexivity, transitivity, entry dominance
      - Verified immediate-dominator tree `IdomValid` → `idomWalk_implies_dominates`
      - Natural loop `NatLoop` & preheader dominance over all loop-body blocks
      - `LoopPreservesArrDesc`, `hoist_arr_desc_loop_invariant`,
        `non_aliasing_loop_preserves_src_elems`
      - `s1ConstCacheGet` (immortal fast path vs live slow path),
        `s1ConstCacheGet_immortal_pure`, `hoist_immortal_const_cache_get_sound`

    Part 5 — End-to-End Combined Soundness Theorem (COW Elision + Dominator LICM + Const Cache)
      - Fused array-transform loop: unoptimized baseline vs hoisted & COW-elided loop
      - Master theorem `arr_uniq_cow_elide_and_dom_hoist_sound`

    Part 6 — Executable Decidable Negative-Control Counterexample Theorems (`¬ ...`)
      - 8 concrete counterexamples proving that dropping any single precondition breaks soundness:
        `rc = 2` COW elision, immortal const-cache COW elision, `sharedCow = true` elision,
        post-`dupReg` elision, hoisting across reallocating push, hoisting across COW clone,
        hoisting non-immortal `s1_const_cache_get`, and non-dominating CFG hoisting

    Part 7 — Executable Kernel-Checked Positive Witnesses & Zero-Trust Axiom Audit (`#guard_msgs`)

  Check with:
    lean --trust=0 -DwarningAsError=true verify/lean/ArrUniqCowElideSound.lean
-/

namespace ZedVerify.ArrUniqCowElideSound

/-! ============================================================================
    Part 1: Flat-Array Heap Model, Perceus Reference Counts & RC-Balance Conservation
    ============================================================================ -/

/-- Heap address of an `S1Arr` header object. -/
abbrev Addr := Nat

/-- Address of a flat backing data buffer (`arr->data`). -/
abbrev DataPtr := Nat

/-- Virtual register identifier. -/
abbrev Reg := Nat

/-- Basic block identifier in a CFG. -/
abbrev BlockId := Nat

/-- Constant-cache slot index passed to `s1_const_cache_get(slot)`. -/
abbrev ConstSlot := Nat

/-- Perceus reference count state on an `S1RcHdr`.
    Mirrors `rt_shim.c`: `.immortal` represents `S1_RC_IMMORTAL` (`UINT64_MAX`),
    which is never incremented or decremented and never mutated in place. -/
inductive RcState where
  | live (n : Nat) : RcState
  | immortal : RcState
  deriving DecidableEq, Repr

/-- Increment an RC state (`s1_rc_dup`); immortal headers are unchanged. -/
def RcState.inc : RcState → RcState
  | .live n => .live (n + 1)
  | .immortal => .immortal

/-- Decrement an RC state (`s1_rc_drop`); immortal headers are unchanged. -/
def RcState.dec : RcState → RcState
  | .live (n + 1) => .live n
  | .live 0 => .live 0
  | .immortal => .immortal

/-- True iff the header represents a live object (either `rc ≥ 1` or `.immortal`). -/
def RcState.isAlive : RcState → Bool
  | .live n => n > 0
  | .immortal => true

/-- True iff the header has unique ownership (`rc == 1`). -/
def RcState.isUnique : RcState → Bool
  | .live 1 => true
  | _ => false

theorem RcState.inc_dec_live (n : Nat) : (RcState.live n).inc.dec = .live n := rfl

theorem RcState.dec_inc_live (n : Nat) : (RcState.live (n + 1)).dec.inc = .live (n + 1) := rfl

theorem RcState.inc_immortal : RcState.immortal.inc = .immortal := rfl

theorem RcState.dec_immortal : RcState.immortal.dec = .immortal := rfl

theorem RcState.isUnique_iff (r : RcState) : r.isUnique = true ↔ r = .live 1 := by
  cases r with
  | live n =>
    cases n with
    | zero => simp [RcState.isUnique]
    | succ k =>
      cases k with
      | zero => simp [RcState.isUnique]
      | succ m => simp [RcState.isUnique]
  | immortal => simp [RcState.isUnique]

/-- Flat array header mirroring `S1Arr` + `S1RcHdr` in `rt_shim.c`. -/
structure ArrHeader where
  rc : RcState
  data : DataPtr
  len : Nat
  cap : Nat
  sharedCow : Bool
  flat : Bool
  deriving DecidableEq, Repr

/-- True iff an array header is dynamically eligible for in-place COW-elided mutation. -/
def ArrHeader.isUniqueOwned (h : ArrHeader) : Bool :=
  h.rc.isUnique && !h.sharedCow

theorem ArrHeader.isUniqueOwned_iff (h : ArrHeader) :
    h.isUniqueOwned = true ↔ h.rc = .live 1 ∧ h.sharedCow = false := by
  unfold ArrHeader.isUniqueOwned
  rw [Bool.and_eq_true, RcState.isUnique_iff]
  cases h.sharedCow <;> simp

/-- Flat contiguous backing data buffer (`int64_t[]`). -/
structure DataBuf where
  elems : List Int
  deriving DecidableEq, Repr

/-- Pure functional list update preserving length. -/
def listSet : List Int → Nat → Int → List Int
  | [], _, _ => []
  | _ :: xs, 0, v => v :: xs
  | x :: xs, n + 1, v => x :: listSet xs n v

theorem listSet_length (xs : List Int) (i : Nat) (v : Int) :
    (listSet xs i v).length = xs.length := by
  induction xs generalizing i with
  | nil => simp [listSet]
  | cons x xs ih =>
    cases i with
    | zero => simp [listSet]
    | succ k => simp [listSet, ih]

theorem listSet_getElem?_eq (xs : List Int) (i : Nat) (v : Int) (h : i < xs.length) :
    (listSet xs i v)[i]? = some v := by
  induction xs generalizing i with
  | nil => simp at h
  | cons x xs ih =>
    cases i with
    | zero => simp [listSet]
    | succ k =>
      simp only [listSet, List.getElem?_cons_succ]
      exact ih k (Nat.lt_of_succ_lt_succ h)

theorem listSet_getElem?_ne (xs : List Int) (i j : Nat) (v : Int) (hne : j ≠ i) :
    (listSet xs i v)[j]? = xs[j]? := by
  induction xs generalizing i j with
  | nil => simp [listSet]
  | cons x xs ih =>
    cases i with
    | zero =>
      cases j with
      | zero => exact absurd rfl hne
      | succ m => simp [listSet]
    | succ k =>
      cases j with
      | zero => simp [listSet]
      | succ m =>
        simp only [listSet, List.getElem?_cons_succ]
        exact ih k m (fun heq => hne (congrArg Nat.succ heq))

/-- Runtime values stored in virtual registers. -/
inductive Val where
  | vInt (n : Int) : Val
  | vArr (a : Addr) : Val
  | vDataPtr (p : DataPtr) : Val
  | vNull : Val
  deriving DecidableEq, Repr

/-- Runtime heap combining `S1Arr` headers, flat backing buffers, and `g_const_cache`. -/
structure Heap where
  arrs : Addr → Option ArrHeader
  bufs : DataPtr → Option DataBuf
  nextAddr : Addr
  nextBuf : DataPtr
  constCache : ConstSlot → Option Addr

/-- Functional update helper on `Nat`-indexed maps. -/
def mapUpdate {α : Type} (m : Nat → α) (k : Nat) (v : α) : Nat → α :=
  fun x => if x == k then v else m x

theorem mapUpdate_eq {α : Type} (m : Nat → α) (k : Nat) (v : α) :
    mapUpdate m k v k = v := by
  simp [mapUpdate]

theorem mapUpdate_ne {α : Type} (m : Nat → α) (k x : Nat) (v : α) (h : x ≠ k) :
    mapUpdate m k v x = m x := by
  have hbeq : (x == k) = false := beq_false_of_ne h
  simp [mapUpdate, hbeq]

/-- Backing-buffer non-aliasing invariant:
    no two distinct allocated arrays may share a `DataPtr` unless at least one
    is explicitly marked `sharedCow = true`. In particular, a non-`sharedCow`
    array has exclusive ownership of its backing buffer `hdr.data`. -/
def BufDisjoint (H : Heap) : Prop :=
  ∀ a₁ a₂ hdr₁ hdr₂,
    H.arrs a₁ = some hdr₁ →
    H.arrs a₂ = some hdr₂ →
    a₁ ≠ a₂ →
    hdr₁.sharedCow = false →
    hdr₁.data ≠ hdr₂.data

/-- Constant-cache well-formedness: every populated `g_const_cache` slot points to
    an allocated flat array header with a valid buffer and `sharedCow = false`. -/
def ConstCacheWF (H : Heap) : Prop :=
  ∀ s a, H.constCache s = some a →
    ∃ hdr buf,
      H.arrs a = some hdr ∧
      H.bufs hdr.data = some buf ∧
      hdr.flat = true ∧
      hdr.sharedCow = false ∧
      hdr.len ≤ buf.elems.length ∧
      hdr.len ≤ hdr.cap

/-- Full heap well-formedness invariant. -/
structure HeapWF (H : Heap) : Prop where
  addrFresh : ∀ a, a ≥ H.nextAddr → H.arrs a = none
  bufFresh : ∀ p, p ≥ H.nextBuf → H.bufs p = none
  hdrBufValid : ∀ a hdr, H.arrs a = some hdr →
    ∃ buf, H.bufs hdr.data = some buf ∧ hdr.len ≤ buf.elems.length ∧ hdr.len ≤ hdr.cap
  bufDisjoint : BufDisjoint H
  cacheWF : ConstCacheWF H

/-- Any allocated array address in a well-formed heap is strictly below `H.nextAddr`. -/
theorem HeapWF.addr_lt_next {H : Heap} (hwf : HeapWF H) {a : Addr} {hdr : ArrHeader}
    (h : H.arrs a = some hdr) : a < H.nextAddr :=
  Nat.lt_of_not_le fun hge => by
    have hnone := hwf.addrFresh a hge
    rw [hnone] at h; cases h

/-- Any allocated buffer pointer in a well-formed heap is strictly below `H.nextBuf`. -/
theorem HeapWF.buf_lt_next {H : Heap} (hwf : HeapWF H) {p : DataPtr} {buf : DataBuf}
    (h : H.bufs p = some buf) : p < H.nextBuf :=
  Nat.lt_of_not_le fun hge => by
    have hnone := hwf.bufFresh p hge
    rw [hnone] at h; cases h

/-- Empty initial heap. -/
def Heap.empty : Heap :=
  { arrs := fun _ => none
    bufs := fun _ => none
    nextAddr := 0
    nextBuf := 0
    constCache := fun _ => none }

theorem Heap.empty_wf : HeapWF Heap.empty := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro a _; rfl
  · intro p _; rfl
  · intro a hdr h; simp [Heap.empty] at h
  · intro a₁ a₂ hdr₁ hdr₂ h₁; simp [Heap.empty] at h₁
  · intro s a h; simp [Heap.empty] at h

/-- Allocate a fresh flat array with initial elements `xs`, `rc = .live 1`, `sharedCow = false`. -/
def arrAlloc (H : Heap) (xs : List Int) : Heap × Addr :=
  let a := H.nextAddr
  let p := H.nextBuf
  let hdr : ArrHeader :=
    { rc := .live 1
      data := p
      len := xs.length
      cap := xs.length
      sharedCow := false
      flat := true }
  let H' : Heap :=
    { H with
      arrs := mapUpdate H.arrs a (some hdr)
      bufs := mapUpdate H.bufs p (some ⟨xs⟩)
      nextAddr := a + 1
      nextBuf := p + 1 }
  (H', a)

theorem arrAlloc_lookup (H : Heap) (xs : List Int) :
    let res := arrAlloc H xs
    res.1.arrs res.2 = some ⟨.live 1, H.nextBuf, xs.length, xs.length, false, true⟩ := by
  simp [arrAlloc, mapUpdate]

theorem arrAlloc_preserves_wf (H : Heap) (xs : List Int) (hwf : HeapWF H) :
    HeapWF (arrAlloc H xs).1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro a ha
    dsimp only [arrAlloc] at ha ⊢
    have hne : a ≠ H.nextAddr := Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) ha)
    rw [mapUpdate_ne _ _ _ _ hne]
    exact hwf.addrFresh a (Nat.le_of_succ_le ha)
  · intro p hp
    dsimp only [arrAlloc] at hp ⊢
    have hne : p ≠ H.nextBuf := Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) hp)
    rw [mapUpdate_ne _ _ _ _ hne]
    exact hwf.bufFresh p (Nat.le_of_succ_le hp)
  · intro a hdr hget
    dsimp only [arrAlloc] at hget ⊢
    by_cases heq : a = H.nextAddr
    · subst heq
      rw [mapUpdate_eq] at hget; cases hget
      refine ⟨⟨xs⟩, ?_, Nat.le_refl _, Nat.le_refl _⟩
      rw [mapUpdate_eq]
    · rw [mapUpdate_ne _ _ _ _ heq] at hget
      rcases hwf.hdrBufValid a hdr hget with ⟨buf, hbuf, hlen, hcap⟩
      have hpne : hdr.data ≠ H.nextBuf := Nat.ne_of_lt (hwf.buf_lt_next hbuf)
      refine ⟨buf, ?_, hlen, hcap⟩
      rw [mapUpdate_ne _ _ _ _ hpne]; exact hbuf
  · intro a₁ a₂ hdr₁ hdr₂ h₁ h₂ hne hsc
    dsimp only [arrAlloc] at h₁ h₂
    by_cases h1eq : a₁ = H.nextAddr
    · subst h1eq
      rw [mapUpdate_eq] at h₁; cases h₁
      have h2ne : a₂ ≠ H.nextAddr := fun hc => hne hc.symm
      rw [mapUpdate_ne _ _ _ _ h2ne] at h₂
      rcases hwf.hdrBufValid a₂ hdr₂ h₂ with ⟨buf₂, hbuf₂, _, _⟩
      exact Ne.symm (Nat.ne_of_lt (hwf.buf_lt_next hbuf₂))
    · rw [mapUpdate_ne _ _ _ _ h1eq] at h₁
      by_cases h2eq : a₂ = H.nextAddr
      · subst h2eq
        rw [mapUpdate_eq] at h₂; cases h₂
        rcases hwf.hdrBufValid a₁ hdr₁ h₁ with ⟨buf₁, hbuf₁, _, _⟩
        exact Nat.ne_of_lt (hwf.buf_lt_next hbuf₁)
      · rw [mapUpdate_ne _ _ _ _ h2eq] at h₂
        exact hwf.bufDisjoint a₁ a₂ hdr₁ hdr₂ h₁ h₂ hne hsc
  · intro s a hcs
    dsimp only [arrAlloc] at hcs ⊢
    rcases hwf.cacheWF s a hcs with ⟨hdr, buf, harr, hbuf, hfl, hsc, hlen, hcap⟩
    have hane : a ≠ H.nextAddr := Nat.ne_of_lt (hwf.addr_lt_next harr)
    have hpne : hdr.data ≠ H.nextBuf := Nat.ne_of_lt (hwf.buf_lt_next hbuf)
    refine ⟨hdr, buf, ?_, ?_, hfl, hsc, hlen, hcap⟩
    · rw [mapUpdate_ne _ _ _ _ hane]; exact harr
    · rw [mapUpdate_ne _ _ _ _ hpne]; exact hbuf

/-- Generic header-RC update helper (used by both `rcDup` and `rcDrop`). -/
def updateRc (H : Heap) (a : Addr) (f : RcState → RcState) : Heap :=
  match H.arrs a with
  | none => H
  | some hdr =>
    { H with arrs := mapUpdate H.arrs a (some { hdr with rc := f hdr.rc }) }

/-- Increment reference count on array `a` (`s1_rc_dup`). -/
def rcDup (H : Heap) (a : Addr) : Heap := updateRc H a RcState.inc

/-- Decrement reference count on array `a` (`s1_rc_drop`). -/
def rcDrop (H : Heap) (a : Addr) : Heap := updateRc H a RcState.dec

theorem updateRc_preserves_wf (H : Heap) (a : Addr) (f : RcState → RcState) (hwf : HeapWF H) :
    HeapWF (updateRc H a f) := by
  unfold updateRc
  cases hget : H.arrs a with
  | none => exact hwf
  | some hdr =>
    dsimp only
    have ha_lt := hwf.addr_lt_next hget
    refine ⟨?_, hwf.bufFresh, ?_, ?_, ?_⟩
    · intro x hx
      dsimp only at hx ⊢
      have hne : x ≠ a := Nat.ne_of_gt (Nat.lt_of_lt_of_le ha_lt hx)
      rw [mapUpdate_ne _ _ _ _ hne]
      exact hwf.addrFresh x hx
    · intro x xhdr hmx
      dsimp only at hmx ⊢
      by_cases hxeq : x = a
      · subst hxeq
        rw [mapUpdate_eq] at hmx; cases hmx
        exact hwf.hdrBufValid x hdr hget
      · rw [mapUpdate_ne _ _ _ _ hxeq] at hmx
        exact hwf.hdrBufValid x xhdr hmx
    · intro a₁ a₂ hdr₁ hdr₂ h₁ h₂ hne hsc
      dsimp only at h₁ h₂
      by_cases h1eq : a₁ = a
      · subst h1eq
        rw [mapUpdate_eq] at h₁; cases h₁
        have h2ne : a₂ ≠ a₁ := fun hc => hne hc.symm
        rw [mapUpdate_ne _ _ _ _ h2ne] at h₂
        exact hwf.bufDisjoint a₁ a₂ hdr hdr₂ hget h₂ hne hsc
      · rw [mapUpdate_ne _ _ _ _ h1eq] at h₁
        by_cases h2eq : a₂ = a
        · subst h2eq
          rw [mapUpdate_eq] at h₂; cases h₂
          exact hwf.bufDisjoint a₁ a₂ hdr₁ hdr h₁ hget hne hsc
        · rw [mapUpdate_ne _ _ _ _ h2eq] at h₂
          exact hwf.bufDisjoint a₁ a₂ hdr₁ hdr₂ h₁ h₂ hne hsc
    · intro s x hcs
      dsimp only at hcs ⊢
      rcases hwf.cacheWF s x hcs with ⟨xhdr, xbuf, xarr, xbuf_eq, hfl, hsc, hlen, hcap⟩
      by_cases hxeq : x = a
      · subst hxeq
        rw [hget] at xarr; cases xarr
        refine ⟨{ hdr with rc := f hdr.rc }, xbuf, ?_, xbuf_eq, hfl, hsc, hlen, hcap⟩
        rw [mapUpdate_eq]
      · refine ⟨xhdr, xbuf, ?_, xbuf_eq, hfl, hsc, hlen, hcap⟩
        rw [mapUpdate_ne _ _ _ _ hxeq]; exact xarr

theorem rcDup_preserves_wf (H : Heap) (a : Addr) (hwf : HeapWF H) : HeapWF (rcDup H a) :=
  updateRc_preserves_wf H a RcState.inc hwf

theorem rcDrop_preserves_wf (H : Heap) (a : Addr) (hwf : HeapWF H) : HeapWF (rcDrop H a) :=
  updateRc_preserves_wf H a RcState.dec hwf

theorem updateRc_arrs_ne (H : Heap) (a0 a : Addr) (f : RcState → RcState) (hne : a ≠ a0) :
    (updateRc H a0 f).arrs a = H.arrs a ∧
    (updateRc H a0 f).constCache = H.constCache ∧
    (updateRc H a0 f).nextAddr = H.nextAddr := by
  unfold updateRc
  cases H.arrs a0 with
  | none => exact ⟨rfl, rfl, rfl⟩
  | some hdr => exact ⟨mapUpdate_ne _ _ _ _ hne, rfl, rfl⟩

/-- Count the number of live register bindings holding `.vArr a`. -/
def liveRefCount (roots : List (Reg × Val)) (a : Addr) : Nat :=
  match roots with
  | [] => 0
  | (_, .vArr b) :: rest => (if b == a then 1 else 0) + liveRefCount rest a
  | _ :: rest => liveRefCount rest a

/-- RC-balance conservation invariant:
    for every non-immortal allocated array `a` in `H`, its stored reference count `n`
    equals the exact number of live references `liveRefCount roots a`. -/
def RcBalanced (H : Heap) (roots : List (Reg × Val)) : Prop :=
  ∀ a hdr n, H.arrs a = some hdr → hdr.rc = .live n → n = liveRefCount roots a

theorem liveRefCount_cons_same (r : Reg) (a : Addr) (roots : List (Reg × Val)) :
    liveRefCount ((r, .vArr a) :: roots) a = liveRefCount roots a + 1 := by
  simp [liveRefCount, Nat.add_comm]

theorem liveRefCount_cons_other (r : Reg) (a b : Addr) (roots : List (Reg × Val)) (hne : b ≠ a) :
    liveRefCount ((r, .vArr b) :: roots) a = liveRefCount roots a := by
  have hbeq : (b == a) = false := beq_false_of_ne hne
  simp [liveRefCount, hbeq]

theorem liveRefCount_mem_pos {roots : List (Reg × Val)} {r : Reg} {a : Addr}
    (hmem : (r, .vArr a) ∈ roots) : liveRefCount roots a ≥ 1 := by
  induction roots with
  | nil => cases hmem
  | cons hd tl ih =>
    rcases hd with ⟨r0, v0⟩
    cases hmem with
    | head => simp [liveRefCount]
    | tail _ htl =>
      have hge := ih htl
      cases v0 with
      | vArr b => simp only [liveRefCount]; omega
      | vInt _ => simpa [liveRefCount] using hge
      | vDataPtr _ => simpa [liveRefCount] using hge
      | vNull => simpa [liveRefCount] using hge

/-- Key RC-conservation lemma: if two distinct registers in `roots` both hold `.vArr a`,
    then `liveRefCount roots a ≥ 2`. -/
theorem liveRefCount_two_distinct_ge_two {roots : List (Reg × Val)} {r₁ r₂ : Reg} {a : Addr}
    (h1 : (r₁, .vArr a) ∈ roots) (h2 : (r₂, .vArr a) ∈ roots) (hne : r₁ ≠ r₂) :
    liveRefCount roots a ≥ 2 := by
  induction roots with
  | nil => cases h1
  | cons hd tl ih =>
    rcases hd with ⟨r0, v0⟩
    cases h1 with
    | head =>
      cases h2 with
      | head => exact absurd rfl hne
      | tail _ h2tl =>
        have hge := liveRefCount_mem_pos h2tl
        simp only [liveRefCount, beq_self_eq_true, ↓reduceIte]
        omega
    | tail _ h1tl =>
      cases h2 with
      | head =>
        have hge := liveRefCount_mem_pos h1tl
        simp only [liveRefCount, beq_self_eq_true, ↓reduceIte]
        omega
      | tail _ h2tl =>
        have hge := ih h1tl h2tl
        cases v0 with
        | vArr b => simp only [liveRefCount]; omega
        | vInt _ => simpa [liveRefCount] using hge
        | vDataPtr _ => simpa [liveRefCount] using hge
        | vNull => simpa [liveRefCount] using hge

/-- Fundamental non-aliasing theorem from RC-balance conservation:
    if `RcBalanced H roots` and `H.arrs a` has `rc = .live 1`, then NO two distinct
    registers in `roots` can alias `a`. -/
theorem rcBalanced_unique_no_alias {H : Heap} {roots : List (Reg × Val)} {a : Addr} {hdr : ArrHeader}
    {r₁ r₂ : Reg}
    (hbal : RcBalanced H roots)
    (harr : H.arrs a = some hdr)
    (huniq : hdr.rc = .live 1)
    (h1 : (r₁, .vArr a) ∈ roots)
    (h2 : (r₂, .vArr a) ∈ roots) :
    r₁ = r₂ :=
  Decidable.byContradiction fun hne => by
    have hge := liveRefCount_two_distinct_ge_two h1 h2 hne
    have heq := hbal a hdr 1 harr huniq
    omega

/-- RC-balance conservation under `rcDup` when pushing a new root binding for `a`. -/
theorem rcDup_preserves_rcBalanced {H : Heap} {roots : List (Reg × Val)} {r : Reg} {a : Addr}
    (hbal : RcBalanced H roots) :
    RcBalanced (rcDup H a) ((r, .vArr a) :: roots) := by
  intro x xhdr n hx hrc
  unfold rcDup updateRc at hx
  cases hget : H.arrs a with
  | none =>
    rw [hget] at hx
    have hne : x ≠ a := fun hc => by subst hc; rw [hget] at hx; cases hx
    have hprev := hbal x xhdr n hx hrc
    rw [liveRefCount_cons_other r x a roots hne.symm]
    exact hprev
  | some ahdr =>
    rw [hget] at hx
    dsimp only at hx
    by_cases hxeq : x = a
    · subst hxeq
      rw [mapUpdate_eq] at hx; cases hx
      cases hahrc : ahdr.rc with
      | immortal => simp [hahrc, RcState.inc] at hrc
      | live m =>
        simp [hahrc, RcState.inc] at hrc
        subst hrc
        have hprev := hbal x ahdr m hget hahrc
        rw [liveRefCount_cons_same, hprev]
    · rw [mapUpdate_ne _ _ _ _ hxeq] at hx
      have hprev := hbal x xhdr n hx hrc
      rw [liveRefCount_cons_other r x a roots (Ne.symm hxeq)]
      exact hprev


/-! ============================================================================
    Part 2: Dynamic COW Semantics vs. Elided In-Place Update (`rc == 1`)
    ============================================================================ -/

/-- Bounds-checked flat array element load (`arr[idx]`). -/
def arrGet (H : Heap) (a : Addr) (idx : Nat) : Option Int :=
  match H.arrs a with
  | none => none
  | some hdr =>
    if idx < hdr.len then
      match H.bufs hdr.data with
      | none => none
      | some buf => buf.elems[idx]?
    else
      none

/-- Full dynamic COW array element store (`s1_arr_set`):
    - Fast path (`rc == 1 ∧ ¬sharedCow`): mutates backing buffer in place, returns `(H', a)`.
    - Slow path (`rc ≥ 2 ∨ immortal ∨ sharedCow`): clones backing buffer into fresh `(a', p')`,
      decrements old `a`'s RC (unless immortal), and returns `(H', a')`. -/
def arrSetCow (H : Heap) (a : Addr) (idx : Nat) (v : Int) : Option (Heap × Addr) :=
  match H.arrs a with
  | none => none
  | some hdr =>
    if idx < hdr.len then
      match H.bufs hdr.data with
      | none => none
      | some buf =>
        let newElems := listSet buf.elems idx v
        if hdr.isUniqueOwned then
          let H' : Heap :=
            { H with bufs := mapUpdate H.bufs hdr.data (some ⟨newElems⟩) }
          some (H', a)
        else
          let a' := H.nextAddr
          let p' := H.nextBuf
          let oldHdr' : ArrHeader := { hdr with rc := hdr.rc.dec }
          let newHdr : ArrHeader :=
            { rc := .live 1
              data := p'
              len := hdr.len
              cap := hdr.cap
              sharedCow := false
              flat := hdr.flat }
          let arrs1 := mapUpdate H.arrs a (some oldHdr')
          let arrs2 := mapUpdate arrs1 a' (some newHdr)
          let H' : Heap :=
            { H with
              arrs := arrs2
              bufs := mapUpdate H.bufs p' (some ⟨newElems⟩)
              nextAddr := a' + 1
              nextBuf := p' + 1 }
          some (H', a')
    else
      none

/-- COW-elided in-place array element store (skips `rc == 1` check and clone slow path). -/
def arrSetElided (H : Heap) (a : Addr) (idx : Nat) (v : Int) : Option (Heap × Addr) :=
  match H.arrs a with
  | none => none
  | some hdr =>
    if idx < hdr.len then
      match H.bufs hdr.data with
      | none => none
      | some buf =>
        let newElems := listSet buf.elems idx v
        let H' : Heap :=
          { H with bufs := mapUpdate H.bufs hdr.data (some ⟨newElems⟩) }
        some (H', a)
    else
      none

/-- Core COW-elision equivalence theorem:
    whenever `a` has `rc = .live 1` and `sharedCow = false`, the elided in-place store
    `arrSetElided` produces the EXACT same `(Heap, Addr)` as full dynamic `arrSetCow`. -/
theorem arrSetCow_eq_arrSetElided_of_unique (H : Heap) (a : Addr) (hdr : ArrHeader)
    (idx : Nat) (v : Int)
    (harr : H.arrs a = some hdr)
    (hrc : hdr.rc = .live 1)
    (hsc : hdr.sharedCow = false) :
    arrSetCow H a idx v = arrSetElided H a idx v := by
  have huniq : hdr.isUniqueOwned = true := (ArrHeader.isUniqueOwned_iff hdr).mpr ⟨hrc, hsc⟩
  unfold arrSetCow arrSetElided
  rw [harr]
  by_cases hlt : idx < hdr.len
  · simp [hlt, huniq]
  · simp [hlt]

/-- `arrSetElided` leaves ALL `S1Arr` headers, `nextAddr`, and `constCache` unchanged. -/
theorem arrSetElided_preserves_arrs {H H' : Heap} {a a' : Addr} {idx : Nat} {v : Int}
    (h : arrSetElided H a idx v = some (H', a')) :
    H'.arrs = H.arrs ∧ a' = a ∧ H'.nextAddr = H.nextAddr ∧ H'.constCache = H.constCache := by
  unfold arrSetElided at h
  cases harr : H.arrs a with
  | none => rw [harr] at h; cases h
  | some hdr =>
    rw [harr] at h; dsimp only at h
    by_cases hlt : idx < hdr.len
    · simp only [hlt, ↓reduceIte] at h
      cases hbuf : H.bufs hdr.data with
      | none => rw [hbuf] at h; cases h
      | some buf => rw [hbuf] at h; cases h; exact ⟨rfl, rfl, rfl, rfl⟩
    · simp [hlt] at h

/-- `arrSetElided` preserves `HeapWF`. -/
theorem arrSetElided_preserves_wf {H H' : Heap} {a a' : Addr} {idx : Nat} {v : Int}
    (hwf : HeapWF H)
    (h : arrSetElided H a idx v = some (H', a')) :
    HeapWF H' := by
  unfold arrSetElided at h
  cases harr : H.arrs a with
  | none => rw [harr] at h; cases h
  | some hdr =>
    rw [harr] at h; dsimp only at h
    by_cases hlt : idx < hdr.len
    · simp only [hlt, ↓reduceIte] at h
      cases hbuf : H.bufs hdr.data with
      | none => rw [hbuf] at h; cases h
      | some buf =>
        rw [hbuf] at h; cases h
        have hp_lt := hwf.buf_lt_next hbuf
        refine ⟨hwf.addrFresh, ?_, ?_, hwf.bufDisjoint, ?_⟩
        · intro p hp
          dsimp only at hp ⊢
          have hne : p ≠ hdr.data := Nat.ne_of_gt (Nat.lt_of_lt_of_le hp_lt hp)
          rw [mapUpdate_ne _ _ _ _ hne]
          exact hwf.bufFresh p hp
        · intro x xhdr hx
          dsimp only at hx ⊢
          rcases hwf.hdrBufValid x xhdr hx with ⟨xbuf, hxbuf, hlen, hcap⟩
          by_cases hpeq : xhdr.data = hdr.data
          · rw [hpeq] at hxbuf ⊢
            rw [hbuf] at hxbuf; cases hxbuf
            refine ⟨⟨listSet buf.elems idx v⟩, ?_, ?_, hcap⟩
            · rw [mapUpdate_eq]
            · rw [listSet_length]; exact hlen
          · refine ⟨xbuf, ?_, hlen, hcap⟩
            rw [mapUpdate_ne _ _ _ _ hpeq]; exact hxbuf
        · intro s x hcs
          dsimp only at hcs ⊢
          rcases hwf.cacheWF s x hcs with ⟨xhdr, xbuf, xarr, hxbuf, hfl, hsc, hlen, hcap⟩
          by_cases hpeq : xhdr.data = hdr.data
          · rw [hpeq] at hxbuf
            rw [hbuf] at hxbuf; cases hxbuf
            refine ⟨xhdr, ⟨listSet buf.elems idx v⟩, xarr, ?_, hfl, hsc, ?_, hcap⟩
            · rw [hpeq, mapUpdate_eq]
            · rw [listSet_length]; exact hlen
          · refine ⟨xhdr, xbuf, xarr, ?_, hfl, hsc, hlen, hcap⟩
            rw [mapUpdate_ne _ _ _ _ hpeq]; exact hxbuf
    · simp [hlt] at h

/-- `arrSetCow` preserves `HeapWF` on BOTH the fast unique path and the slow clone path. -/
theorem arrSetCow_preserves_wf {H H' : Heap} {a a' : Addr} {idx : Nat} {v : Int}
    (hwf : HeapWF H)
    (h : arrSetCow H a idx v = some (H', a')) :
    HeapWF H' ∧ H.nextAddr ≤ H'.nextAddr := by
  unfold arrSetCow at h
  cases harr : H.arrs a with
  | none => rw [harr] at h; cases h
  | some hdr =>
    rw [harr] at h; dsimp only at h
    by_cases hlt : idx < hdr.len
    · simp only [hlt, ↓reduceIte] at h
      cases hbuf : H.bufs hdr.data with
      | none => rw [hbuf] at h; cases h
      | some buf =>
        rw [hbuf] at h; dsimp only at h
        by_cases huniq : hdr.isUniqueOwned = true
        · simp only [huniq, ↓reduceIte] at h
          cases h
          have hel : arrSetElided H a idx v =
              some ({ H with bufs := mapUpdate H.bufs hdr.data (some ⟨listSet buf.elems idx v⟩) }, a) := by
            unfold arrSetElided; simp [harr, hlt, hbuf]
          exact ⟨arrSetElided_preserves_wf hwf hel, Nat.le_refl _⟩
        · simp only [huniq] at h
          cases h
          have ha_lt := hwf.addr_lt_next harr
          have hp_lt := hwf.buf_lt_next hbuf
          rcases hwf.hdrBufValid a hdr harr with ⟨buf0, hbuf0, hlen0, hcap0⟩
          rw [hbuf] at hbuf0; cases hbuf0
          refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, Nat.le_succ _⟩
          · intro x hx
            dsimp only at hx ⊢
            have hx1 : x ≠ H.nextAddr := Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) hx)
            have hx2 : x ≠ a := Nat.ne_of_gt (Nat.lt_of_lt_of_le ha_lt (Nat.le_of_succ_le hx))
            rw [mapUpdate_ne _ _ _ _ hx1, mapUpdate_ne _ _ _ _ hx2]
            exact hwf.addrFresh x (Nat.le_of_succ_le hx)
          · intro p hp
            dsimp only at hp ⊢
            have hpne : p ≠ H.nextBuf := Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) hp)
            rw [mapUpdate_ne _ _ _ _ hpne]
            exact hwf.bufFresh p (Nat.le_of_succ_le hp)
          · intro x xhdr hx
            dsimp only at hx ⊢
            by_cases hxnew : x = H.nextAddr
            · subst hxnew
              rw [mapUpdate_eq] at hx; cases hx
              refine ⟨⟨listSet buf.elems idx v⟩, ?_, ?_, hcap0⟩
              · rw [mapUpdate_eq]
              · rw [listSet_length]; exact hlen0
            · rw [mapUpdate_ne _ _ _ _ hxnew] at hx
              by_cases hxa : x = a
              · subst hxa
                rw [mapUpdate_eq] at hx; cases hx
                have hpne : hdr.data ≠ H.nextBuf := Nat.ne_of_lt hp_lt
                refine ⟨buf, ?_, hlen0, hcap0⟩
                rw [mapUpdate_ne _ _ _ _ hpne]; exact hbuf
              · rw [mapUpdate_ne _ _ _ _ hxa] at hx
                rcases hwf.hdrBufValid x xhdr hx with ⟨xbuf, hxbuf, hxlen, hxcap⟩
                have hpne : xhdr.data ≠ H.nextBuf := Nat.ne_of_lt (hwf.buf_lt_next hxbuf)
                refine ⟨xbuf, ?_, hxlen, hxcap⟩
                rw [mapUpdate_ne _ _ _ _ hpne]; exact hxbuf
          · intro a₁ a₂ hdr₁ hdr₂ h₁ h₂ hne hsc
            dsimp only at h₁ h₂
            by_cases h1new : a₁ = H.nextAddr
            · subst h1new
              rw [mapUpdate_eq] at h₁; cases h₁
              have h2ne : a₂ ≠ H.nextAddr := fun hc => hne hc.symm
              rw [mapUpdate_ne _ _ _ _ h2ne] at h₂
              by_cases h2a : a₂ = a
              · subst h2a; rw [mapUpdate_eq] at h₂; cases h₂; exact Ne.symm (Nat.ne_of_lt hp_lt)
              · rw [mapUpdate_ne _ _ _ _ h2a] at h₂
                rcases hwf.hdrBufValid a₂ hdr₂ h₂ with ⟨b₂, hb₂, _, _⟩
                exact Ne.symm (Nat.ne_of_lt (hwf.buf_lt_next hb₂))
            · rw [mapUpdate_ne _ _ _ _ h1new] at h₁
              by_cases h2new : a₂ = H.nextAddr
              · subst h2new
                rw [mapUpdate_eq] at h₂; cases h₂
                by_cases h1a : a₁ = a
                · subst h1a; rw [mapUpdate_eq] at h₁; cases h₁; exact Nat.ne_of_lt hp_lt
                · rw [mapUpdate_ne _ _ _ _ h1a] at h₁
                  rcases hwf.hdrBufValid a₁ hdr₁ h₁ with ⟨b₁, hb₁, _, _⟩
                  exact Nat.ne_of_lt (hwf.buf_lt_next hb₁)
              · rw [mapUpdate_ne _ _ _ _ h2new] at h₂
                by_cases h1a : a₁ = a
                · subst h1a
                  rw [mapUpdate_eq] at h₁; cases h₁
                  have h2nea : a₂ ≠ a₁ := fun hc => hne hc.symm
                  rw [mapUpdate_ne _ _ _ _ h2nea] at h₂
                  exact hwf.bufDisjoint a₁ a₂ hdr hdr₂ harr h₂ hne hsc
                · rw [mapUpdate_ne _ _ _ _ h1a] at h₁
                  by_cases h2a : a₂ = a
                  · subst h2a
                    rw [mapUpdate_eq] at h₂; cases h₂
                    exact hwf.bufDisjoint a₁ a₂ hdr₁ hdr h₁ harr hne hsc
                  · rw [mapUpdate_ne _ _ _ _ h2a] at h₂
                    exact hwf.bufDisjoint a₁ a₂ hdr₁ hdr₂ h₁ h₂ hne hsc
          · intro s x hcs
            dsimp only at hcs ⊢
            rcases hwf.cacheWF s x hcs with ⟨xhdr, xbuf, xarr, hxbuf, hfl, hsc, hxlen, hxcap⟩
            have hxnew : x ≠ H.nextAddr := Nat.ne_of_lt (hwf.addr_lt_next xarr)
            have hpne : xhdr.data ≠ H.nextBuf := Nat.ne_of_lt (hwf.buf_lt_next hxbuf)
            by_cases hxa : x = a
            · subst hxa
              rw [harr] at xarr; cases xarr
              refine ⟨{ hdr with rc := hdr.rc.dec }, xbuf, ?_, ?_, hfl, hsc, hxlen, hxcap⟩
              · rw [mapUpdate_ne _ _ _ _ hxnew, mapUpdate_eq]
              · rw [mapUpdate_ne _ _ _ _ hpne]; exact hxbuf
            · refine ⟨xhdr, xbuf, ?_, ?_, hfl, hsc, hxlen, hxcap⟩
              · rw [mapUpdate_ne _ _ _ _ hxnew, mapUpdate_ne _ _ _ _ hxa]; exact xarr
              · rw [mapUpdate_ne _ _ _ _ hpne]; exact hxbuf
    · simp [hlt] at h

/-- `arrSetElided` preserves `RcBalanced` unconditionally (since `arrs` is untouched). -/
theorem arrSetElided_preserves_rcBalanced {H H' : Heap} {roots : List (Reg × Val)}
    {a a' : Addr} {idx : Nat} {v : Int}
    (hbal : RcBalanced H roots)
    (h : arrSetElided H a idx v = some (H', a')) :
    RcBalanced H' roots := by
  have ⟨harrs, _, _, _⟩ := arrSetElided_preserves_arrs h
  intro x xhdr n hx hrc
  rw [harrs] at hx
  exact hbal x xhdr n hx hrc

/-- Read-after-write on the same array and same index returns the written value `v`. -/
theorem arrSetElided_read_same {H H' : Heap} {a a' : Addr} {idx : Nat} {v : Int}
    (hwf : HeapWF H)
    (h : arrSetElided H a idx v = some (H', a')) :
    arrGet H' a idx = some v := by
  unfold arrSetElided at h
  cases harr : H.arrs a with
  | none => rw [harr] at h; cases h
  | some hdr =>
    rw [harr] at h; dsimp only at h
    by_cases hlt : idx < hdr.len
    · simp only [hlt, ↓reduceIte] at h
      cases hbuf : H.bufs hdr.data with
      | none => rw [hbuf] at h; cases h
      | some buf =>
        rw [hbuf] at h; cases h
        rcases hwf.hdrBufValid a hdr harr with ⟨buf0, hbuf0, hlen0, _⟩
        rw [hbuf] at hbuf0; cases hbuf0
        unfold arrGet
        simp only [harr, hlt, ↓reduceIte]
        rw [mapUpdate_eq]
        exact listSet_getElem?_eq buf.elems idx v (Nat.lt_of_lt_of_le hlt hlen0)
    · simp [hlt] at h

/-- Read-after-write on the same array at a different index `j ≠ idx` is unchanged. -/
theorem arrSetElided_read_other_idx {H H' : Heap} {a a' : Addr} {idx j : Nat} {v : Int}
    (h : arrSetElided H a idx v = some (H', a'))
    (hne : j ≠ idx) :
    arrGet H' a j = arrGet H a j := by
  unfold arrSetElided at h
  cases harr : H.arrs a with
  | none => rw [harr] at h; cases h
  | some hdr =>
    rw [harr] at h; dsimp only at h
    by_cases hlt : idx < hdr.len
    · simp only [hlt, ↓reduceIte] at h
      cases hbuf : H.bufs hdr.data with
      | none => rw [hbuf] at h; cases h
      | some buf =>
        rw [hbuf] at h; cases h
        unfold arrGet
        simp only [harr]
        by_cases hjlt : j < hdr.len
        · simp only [hjlt, ↓reduceIte]
          rw [mapUpdate_eq, hbuf]
          exact listSet_getElem?_ne buf.elems idx j v hne
        · simp [hjlt]
    · simp [hlt] at h

/-- Non-aliasing theorem for `arrSetElided`:
    under `HeapWF` (specifically `BufDisjoint`), mutating a non-`sharedCow` array `a`
    in place NEVER changes `arrGet H b j` for any distinct array `b ≠ a`. -/
theorem arrSetElided_preserves_other_arr {H H' : Heap} {a a' b : Addr} {hdr : ArrHeader}
    {idx j : Nat} {v : Int}
    (hwf : HeapWF H)
    (harr : H.arrs a = some hdr)
    (hsc : hdr.sharedCow = false)
    (h : arrSetElided H a idx v = some (H', a'))
    (hne : b ≠ a) :
    arrGet H' b j = arrGet H b j := by
  unfold arrSetElided at h
  rw [harr] at h; dsimp only at h
  by_cases hlt : idx < hdr.len
  · simp only [hlt, ↓reduceIte] at h
    cases hbuf : H.bufs hdr.data with
    | none => rw [hbuf] at h; cases h
    | some buf =>
      rw [hbuf] at h; cases h
      unfold arrGet
      cases hbarr : H.arrs b with
      | none => rfl
      | some bhdr =>
        have hdata_ne : bhdr.data ≠ hdr.data :=
          Ne.symm (hwf.bufDisjoint a b hdr bhdr harr hbarr (Ne.symm hne) hsc)
        by_cases hjlt : j < bhdr.len
        · simp only [hjlt, ↓reduceIte]
          rw [mapUpdate_ne _ _ _ _ hdata_ne]
        · simp [hjlt]
  · simp [hlt] at h

/-- Slow-path COW preservation theorem:
    when `arrSetCow` takes the clone path (`¬hdr.isUniqueOwned`), the original alias `a`
    retains its EXACT original elements at every index `j`! -/
theorem arrSetCow_slow_preserves_alias_elems {H H' : Heap} {a a' : Addr} {hdr : ArrHeader}
    {idx j : Nat} {v : Int}
    (hwf : HeapWF H)
    (harr : H.arrs a = some hdr)
    (hnotuniq : hdr.isUniqueOwned = false)
    (h : arrSetCow H a idx v = some (H', a')) :
    arrGet H' a j = arrGet H a j ∧ a' ≠ a := by
  have ha_lt := hwf.addr_lt_next harr
  unfold arrSetCow at h
  rw [harr] at h; dsimp only at h
  by_cases hlt : idx < hdr.len
  · simp only [hlt, ↓reduceIte] at h
    cases hbuf : H.bufs hdr.data with
    | none => rw [hbuf] at h; cases h
    | some buf =>
      rw [hbuf, hnotuniq] at h
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      cases h
      have hne_addr : a ≠ H.nextAddr := Nat.ne_of_lt ha_lt
      have hne_buf : hdr.data ≠ H.nextBuf := Nat.ne_of_lt (hwf.buf_lt_next hbuf)
      constructor
      · unfold arrGet
        dsimp only
        rw [mapUpdate_ne _ _ _ _ hne_addr, mapUpdate_eq, harr]
        dsimp only
        by_cases hjlt : j < hdr.len
        · simp only [hjlt, ↓reduceIte]
          rw [mapUpdate_ne _ _ _ _ hne_buf]
        · simp [hjlt]
      · exact Ne.symm hne_addr
  · simp [hlt] at h

/-- Dynamic array push (`s1_arr_push`) modeling both in-place capacity-available push
    and reallocating push (when `len == cap` or not uniquely owned), which changes `arr->data`
    and `arr->len`. -/
def arrPushCow (H : Heap) (a : Addr) (v : Int) : Option (Heap × Addr) :=
  match H.arrs a with
  | none => none
  | some hdr =>
    match H.bufs hdr.data with
    | none => none
    | some buf =>
      let newElems := buf.elems ++ [v]
      if hdr.isUniqueOwned && hdr.len < hdr.cap then
        let newHdr := { hdr with len := hdr.len + 1 }
        let H' : Heap :=
          { H with
            arrs := mapUpdate H.arrs a (some newHdr)
            bufs := mapUpdate H.bufs hdr.data (some ⟨newElems⟩) }
        some (H', a)
      else
        let a' := H.nextAddr
        let p' := H.nextBuf
        let newCap := if hdr.cap == 0 then 4 else hdr.cap * 2
        let oldHdr' := { hdr with rc := hdr.rc.dec }
        let newHdr : ArrHeader :=
          { rc := .live 1
            data := p'
            len := hdr.len + 1
            cap := max (hdr.len + 1) newCap
            sharedCow := false
            flat := hdr.flat }
        let arrs1 := mapUpdate H.arrs a (some oldHdr')
        let arrs2 := mapUpdate arrs1 a' (some newHdr)
        let H' : Heap :=
          { H with
            arrs := arrs2
            bufs := mapUpdate H.bufs p' (some ⟨newElems⟩)
            nextAddr := a' + 1
            nextBuf := p' + 1 }
        some (H', a')


/-! ============================================================================
    Part 3: Static Uniqueness Analysis & Soundness of Static COW-Check Elision
    ============================================================================ -/

/-- Register file mapping virtual registers to runtime values. -/
abbrev RegEnv := Reg → Option Val

/-- Static uniqueness abstract environment: `u r = true` means register `r` is statically
    proven to hold a uniquely-owned (`rc == 1`, `sharedCow == false`, non-aliased) array. -/
abbrev UniqEnv := Reg → Bool

/-- Empty static uniqueness environment (nothing proven unique). -/
def UniqEnv.empty : UniqEnv := fun _ => false

/-- Empty runtime register environment. -/
def RegEnv.empty : RegEnv := fun _ => none

/-- Register environment well-formedness: every array address in a register is allocated. -/
def RegEnvWF (H : Heap) (env : RegEnv) : Prop :=
  ∀ r a, env r = some (.vArr a) → a < H.nextAddr

theorem regEnvWF_empty (H : Heap) : RegEnvWF H RegEnv.empty := by
  intro r a h; simp [RegEnv.empty] at h

/-- Stage-1 IR statement language modeling array ownership, RC ops, const cache, and COW elision. -/
inductive Stmt where
  | allocArr (dst : Reg) (initElems : List Int) : Stmt
  | moveReg (dst src : Reg) : Stmt
  | dupReg (dst src : Reg) : Stmt
  | constCacheGet (dst : Reg) (slot : ConstSlot) : Stmt
  | arrGet (dst arrReg : Reg) (idx : Nat) : Stmt
  | arrSet (dst arrReg : Reg) (idx : Nat) (val : Int) (elideCow : Bool) : Stmt
  | dropReg (r : Reg) : Stmt
  | callExternal (dst arg : Reg) : Stmt
  deriving DecidableEq, Repr

/-- Constant-cache lookup operational semantics mirroring `s1_const_cache_get` in `rt_shim.c`:
    - Fast path: immortal cached entry returns `(H, a)` with ZERO heap mutation.
    - Slow path: non-immortal cached entry bumps RC via `rcDup` and returns `(H', a)`. -/
def s1ConstCacheGet (H : Heap) (slot : ConstSlot) : Option (Heap × Addr) :=
  match H.constCache slot with
  | none => none
  | some a =>
    match H.arrs a with
    | none => none
    | some hdr =>
      match hdr.rc with
      | .immortal => some (H, a)
      | .live _ => some (rcDup H a, a)

/-- Immortal const-cache lookup is completely pure (returns identical heap `H`). -/
theorem s1ConstCacheGet_immortal_pure (H : Heap) (slot : ConstSlot) (a : Addr) (hdr : ArrHeader)
    (hcs : H.constCache slot = some a)
    (harr : H.arrs a = some hdr)
    (himm : hdr.rc = .immortal) :
    s1ConstCacheGet H slot = some (H, a) := by
  unfold s1ConstCacheGet
  rw [hcs]; dsimp only
  rw [harr]; dsimp only
  rw [himm]

/-- `s1ConstCacheGet` preserves `HeapWF`, `nextAddr`, and returns an allocated cached address. -/
theorem s1ConstCacheGet_preserves_wf {H H' : Heap} {slot : ConstSlot} {a : Addr}
    (hwf : HeapWF H)
    (h : s1ConstCacheGet H slot = some (H', a)) :
    HeapWF H' ∧ H'.nextAddr = H.nextAddr ∧ a < H.nextAddr ∧ H.constCache slot = some a := by
  unfold s1ConstCacheGet at h
  cases hcs : H.constCache slot with
  | none => rw [hcs] at h; cases h
  | some ca =>
    rw [hcs] at h; dsimp only at h
    cases harr : H.arrs ca with
    | none => rw [harr] at h; cases h
    | some hdr =>
      rw [harr] at h; dsimp only at h
      have hlt := hwf.addr_lt_next harr
      cases hrc : hdr.rc with
      | immortal =>
        rw [hrc] at h; cases h
        exact ⟨hwf, rfl, hlt, rfl⟩
      | live n =>
        rw [hrc] at h; cases h
        refine ⟨rcDup_preserves_wf H a hwf, ?_, hlt, rfl⟩
        unfold rcDup updateRc; rw [harr]

/-- Static uniqueness transfer function `stepUniq`. -/
def stepUniq (u : UniqEnv) : Stmt → UniqEnv
  | .allocArr dst _ => mapUpdate u dst true
  | .moveReg dst src =>
    let wasUniq := u src
    let u1 := mapUpdate u src false
    mapUpdate u1 dst wasUniq
  | .dupReg dst src =>
    let u1 := mapUpdate u src false
    mapUpdate u1 dst false
  | .constCacheGet dst _ => mapUpdate u dst false
  | .arrGet dst _ _ => mapUpdate u dst false
  | .arrSet dst arrReg _ _ _ =>
    let wasUniq := u arrReg
    let u1 := mapUpdate u arrReg false
    mapUpdate u1 dst wasUniq
  | .dropReg r => mapUpdate u r false
  | .callExternal dst arg =>
    let u1 := mapUpdate u arg false
    mapUpdate u1 dst false

/-- Static legality gate for COW-check elision on a single statement. -/
def checkCowElide (u : UniqEnv) : Stmt → Bool
  | .arrSet _ arrReg _ _ true => u arrReg
  | _ => true

/-- Static legality gate for COW-check elision across a block of statements. -/
def checkCowElideBlock : UniqEnv → List Stmt → Bool
  | _, [] => true
  | u, s :: rest => checkCowElide u s && checkCowElideBlock (stepUniq u s) rest

/-- Rewrite a statement to force full dynamic COW (`elideCow := false`). -/
def stripCowElide : Stmt → Stmt
  | .arrSet dst arrReg idx val _ => .arrSet dst arrReg idx val false
  | s => s

/-- Rewrite a block to force full dynamic COW on every `arrSet`. -/
def stripCowElideBlock (ss : List Stmt) : List Stmt :=
  ss.map stripCowElide

theorem stepUniq_stripCowElide (u : UniqEnv) (s : Stmt) :
    stepUniq u (stripCowElide s) = stepUniq u s := by
  cases s <;> rfl

/-- Small-step operational semantics for `Stmt`. -/
def evalStmt (H : Heap) (env : RegEnv) : Stmt → Option (Heap × RegEnv)
  | .allocArr dst initElems =>
    let (H', a) := arrAlloc H initElems
    some (H', mapUpdate env dst (some (.vArr a)))
  | .moveReg dst src =>
    match env src with
    | none => none
    | some v =>
      let env1 := mapUpdate env src none
      some (H, mapUpdate env1 dst (some v))
  | .dupReg dst src =>
    match env src with
    | none => none
    | some (.vArr a) =>
      let H' := rcDup H a
      some (H', mapUpdate env dst (some (.vArr a)))
    | some v =>
      some (H, mapUpdate env dst (some v))
  | .constCacheGet dst slot =>
    match s1ConstCacheGet H slot with
    | none => none
    | some (H', a) => some (H', mapUpdate env dst (some (.vArr a)))
  | .arrGet dst arrReg idx =>
    match env arrReg with
    | some (.vArr a) =>
      match arrGet H a idx with
      | none => none
      | some n => some (H, mapUpdate env dst (some (.vInt n)))
    | _ => none
  | .arrSet dst arrReg idx val elideCow =>
    match env arrReg with
    | some (.vArr a) =>
      let res := if elideCow then arrSetElided H a idx val else arrSetCow H a idx val
      match res with
      | none => none
      | some (H', a') =>
        let env1 := mapUpdate env arrReg none
        some (H', mapUpdate env1 dst (some (.vArr a')))
    | _ => none
  | .dropReg r =>
    match env r with
    | some (.vArr a) => some (rcDrop H a, mapUpdate env r none)
    | some _ => some (H, mapUpdate env r none)
    | none => none
  | .callExternal dst arg =>
    match env arg with
    | some (.vArr a) =>
      let H' := rcDup H a
      some (H', mapUpdate env dst (some (.vInt 0)))
    | some _ => some (H, mapUpdate env dst (some (.vInt 0)))
    | none => none

/-- Multi-step operational semantics over a block of statements. -/
def evalBlock (H : Heap) (env : RegEnv) : List Stmt → Option (Heap × RegEnv)
  | [] => some (H, env)
  | s :: rest =>
    match evalStmt H env s with
    | none => none
    | some (H', env') => evalBlock H' env' rest

/-- Semantic soundness invariant for the static uniqueness analysis:
    every register `r` with `u r = true` holds a valid allocated array `a` with
    `rc = .live 1`, `sharedCow = false`, no other register `r' ≠ r` holds `.vArr a`,
    and `a` is not in the global `constCache`. -/
def UniqSound (H : Heap) (env : RegEnv) (u : UniqEnv) : Prop :=
  ∀ r, u r = true →
    ∃ a hdr,
      env r = some (.vArr a) ∧
      H.arrs a = some hdr ∧
      hdr.rc = .live 1 ∧
      hdr.sharedCow = false ∧
      (∀ r', r' ≠ r → env r' ≠ some (.vArr a)) ∧
      (∀ s, H.constCache s ≠ some a)

theorem uniqSound_empty (H : Heap) (env : RegEnv) : UniqSound H env UniqEnv.empty := by
  intro r h
  simp [UniqEnv.empty] at h

/-- Helper: setting a register `dst` to a non-array optional value while clearing `dst` in `u`
    preserves `UniqSound` and `RegEnvWF`. -/
private theorem uniqSound_set_nonArr {H : Heap} {env : RegEnv} {u : UniqEnv}
    {dst : Reg} {ov : Option Val}
    (hrwf : RegEnvWF H env)
    (hs : UniqSound H env u)
    (hnonArr : ∀ a, ov ≠ some (.vArr a)) :
    UniqSound H (mapUpdate env dst ov) (mapUpdate u dst false) ∧
    RegEnvWF H (mapUpdate env dst ov) := by
  constructor
  · intro r hr
    by_cases hreq : r = dst
    · subst hreq; rw [mapUpdate_eq] at hr; cases hr
    · rw [mapUpdate_ne _ _ _ _ hreq] at hr
      rcases hs r hr with ⟨a, hdr, hreg, harr, hrc, hsc, hnoalias, hnocache⟩
      refine ⟨a, hdr, ?_, harr, hrc, hsc, ?_, hnocache⟩
      · rw [mapUpdate_ne _ _ _ _ hreq]; exact hreg
      · intro r' hr'ne
        by_cases hr'dst : r' = dst
        · subst hr'dst; rw [mapUpdate_eq]; exact hnonArr a
        · rw [mapUpdate_ne _ _ _ _ hr'dst]; exact hnoalias r' hr'ne
  · intro r a hreg
    by_cases hreq : r = dst
    · subst hreq; rw [mapUpdate_eq] at hreg; exact absurd hreg (hnonArr a)
    · rw [mapUpdate_ne _ _ _ _ hreq] at hreg; exact hrwf r a hreg

/-- Helper: weakening `u` by clearing a register `k` preserves `UniqSound`. -/
private theorem uniqSound_weaken {H : Heap} {env : RegEnv} {u : UniqEnv} {k : Reg}
    (hs : UniqSound H env u) : UniqSound H env (mapUpdate u k false) := by
  intro r hr
  by_cases hreq : r = k
  · subst hreq; rw [mapUpdate_eq] at hr; cases hr
  · rw [mapUpdate_ne _ _ _ _ hreq] at hr; exact hs r hr

/-- Helper: transferring ownership of `src` to `dst` when `H` has unchanged `arrs`/`constCache`
    preserves `UniqSound` and `RegEnvWF`. -/
private theorem uniqSound_transfer_same_arrs {H H' : Heap} {env : RegEnv} {u : UniqEnv}
    {dst src : Reg} {v : Val}
    (hrwf : RegEnvWF H env)
    (hs : UniqSound H env u)
    (hsrc : env src = some v)
    (harrs : H'.arrs = H.arrs)
    (hna : H'.nextAddr = H.nextAddr)
    (hcc : H'.constCache = H.constCache) :
    UniqSound H' (mapUpdate (mapUpdate env src none) dst (some v))
      (mapUpdate (mapUpdate u src false) dst (u src)) ∧
    RegEnvWF H' (mapUpdate (mapUpdate env src none) dst (some v)) := by
  constructor
  · intro r hr
    by_cases hreq : r = dst
    · subst hreq
      rw [mapUpdate_eq] at hr
      rcases hs src hr with ⟨a, hdr, hreg, harr, hrc, hsc, hnoalias, hnocache⟩
      rw [hsrc] at hreg; cases hreg
      refine ⟨a, hdr, ?_, ?_, hrc, hsc, ?_, ?_⟩
      · rw [mapUpdate_eq]
      · rw [harrs]; exact harr
      · intro r' hr'ne
        rw [mapUpdate_ne _ _ _ _ hr'ne]
        by_cases hr'src : r' = src
        · subst hr'src; rw [mapUpdate_eq]; intro hc; cases hc
        · rw [mapUpdate_ne _ _ _ _ hr'src]; exact hnoalias r' hr'src
      · rw [hcc]; exact hnocache
    · rw [mapUpdate_ne _ _ _ _ hreq] at hr
      by_cases hrsrc : r = src
      · subst hrsrc; rw [mapUpdate_eq] at hr; cases hr
      · rw [mapUpdate_ne _ _ _ _ hrsrc] at hr
        rcases hs r hr with ⟨a, hdr, hreg, harr, hrc, hsc, hnoalias, hnocache⟩
        refine ⟨a, hdr, ?_, ?_, hrc, hsc, ?_, ?_⟩
        · rw [mapUpdate_ne _ _ _ _ hreq, mapUpdate_ne _ _ _ _ hrsrc]; exact hreg
        · rw [harrs]; exact harr
        · intro r' hr'ne
          by_cases hr'dst : r' = dst
          · subst hr'dst; rw [mapUpdate_eq]
            intro hc; cases hc
            exact hnoalias src (Ne.symm hrsrc) hsrc
          · rw [mapUpdate_ne _ _ _ _ hr'dst]
            by_cases hr'src : r' = src
            · subst hr'src; rw [mapUpdate_eq]; intro hc; cases hc
            · rw [mapUpdate_ne _ _ _ _ hr'src]; exact hnoalias r' hr'ne
        · rw [hcc]; exact hnocache
  · intro r a hreg
    rw [hna]
    by_cases hreq : r = dst
    · subst hreq; rw [mapUpdate_eq] at hreg; cases hreg; exact hrwf src a hsrc
    · rw [mapUpdate_ne _ _ _ _ hreq] at hreg
      by_cases hrsrc : r = src
      · subst hrsrc; rw [mapUpdate_eq] at hreg; cases hreg
      · rw [mapUpdate_ne _ _ _ _ hrsrc] at hreg; exact hrwf r a hreg

/-- Soundness of the static uniqueness transfer function `stepUniq` across every `Stmt`. -/
theorem stepUniq_preserves_sound {H H' : Heap} {env env' : RegEnv} {u : UniqEnv} {s : Stmt}
    (hwf : HeapWF H)
    (hrwf : RegEnvWF H env)
    (hs : UniqSound H env u)
    (hchk : checkCowElide u s = true)
    (heval : evalStmt H env s = some (H', env')) :
    UniqSound H' env' (stepUniq u s) ∧ HeapWF H' ∧ RegEnvWF H' env' := by
  cases s with
  | allocArr dst initElems =>
    simp only [evalStmt] at heval; cases heval
    have hwf' := arrAlloc_preserves_wf H initElems hwf
    refine ⟨?_, hwf', ?_⟩
    · intro r hr
      simp only [stepUniq] at hr
      by_cases hreq : r = dst
      · subst hreq
        refine ⟨H.nextAddr, ⟨.live 1, H.nextBuf, initElems.length, initElems.length, false, true⟩,
          ?_, ?_, rfl, rfl, ?_, ?_⟩
        · dsimp only [arrAlloc]; rw [mapUpdate_eq]
        · dsimp only [arrAlloc]; rw [mapUpdate_eq]
        · intro r' hr'ne hcontra
          rw [mapUpdate_ne _ _ _ _ hr'ne] at hcontra
          exact Nat.lt_irrefl _ (hrwf r' H.nextAddr hcontra)
        · intro cs hcs
          dsimp only [arrAlloc] at hcs
          rcases hwf.cacheWF cs H.nextAddr hcs with ⟨hdr, _, harr, _, _, _, _, _⟩
          exact Nat.lt_irrefl _ (hwf.addr_lt_next harr)
      · rw [mapUpdate_ne _ _ _ _ hreq] at hr
        rcases hs r hr with ⟨a, hdr, hreg, harr, hrc, hsc, hnoalias, hnocache⟩
        have hane : a ≠ H.nextAddr := Nat.ne_of_lt (hwf.addr_lt_next harr)
        refine ⟨a, hdr, ?_, ?_, hrc, hsc, ?_, ?_⟩
        · rw [mapUpdate_ne _ _ _ _ hreq]; exact hreg
        · dsimp only [arrAlloc]; rw [mapUpdate_ne _ _ _ _ hane]; exact harr
        · intro r' hr'ne
          by_cases hr'dst : r' = dst
          · subst hr'dst; dsimp only [arrAlloc]; rw [mapUpdate_eq]
            intro hc; cases hc; exact hane rfl
          · rw [mapUpdate_ne _ _ _ _ hr'dst]; exact hnoalias r' hr'ne
        · intro cs hcs; exact hnocache cs hcs
    · intro r a hreg
      dsimp only [arrAlloc] at hreg ⊢
      by_cases hreq : r = dst
      · subst hreq; rw [mapUpdate_eq] at hreg; cases hreg; exact Nat.lt_succ_self _
      · rw [mapUpdate_ne _ _ _ _ hreq] at hreg
        exact Nat.lt_succ_of_lt (hrwf r a hreg)

  | moveReg dst src =>
    simp only [evalStmt] at heval
    cases hsrc : env src with
    | none => rw [hsrc] at heval; cases heval
    | some v =>
      rw [hsrc] at heval; cases heval
      have ⟨hs', hrwf'⟩ := uniqSound_transfer_same_arrs (dst := dst) hrwf hs hsrc rfl rfl rfl
      exact ⟨hs', hwf, hrwf'⟩

  | dupReg dst src =>
    simp only [evalStmt] at heval
    cases hsrc : env src with
    | none => rw [hsrc] at heval; cases heval
    | some v =>
      rw [hsrc] at heval
      cases v with
      | vArr a0 =>
        cases heval
        have hwf' := rcDup_preserves_wf H a0 hwf
        refine ⟨?_, hwf', ?_⟩
        · intro r hr
          simp only [stepUniq] at hr
          by_cases hreq : r = dst
          · subst hreq; rw [mapUpdate_eq] at hr; cases hr
          · rw [mapUpdate_ne _ _ _ _ hreq] at hr
            by_cases hrsrc : r = src
            · subst hrsrc; rw [mapUpdate_eq] at hr; cases hr
            · rw [mapUpdate_ne _ _ _ _ hrsrc] at hr
              rcases hs r hr with ⟨a, hdr, hreg, harr, hrc, hsc, hnoalias, hnocache⟩
              have hane : a ≠ a0 := fun hc => by subst hc; exact hnoalias src (Ne.symm hrsrc) hsrc
              have ⟨harr', hcc', _⟩ := updateRc_arrs_ne H a0 a RcState.inc hane
              refine ⟨a, hdr, ?_, ?_, hrc, hsc, ?_, ?_⟩
              · rw [mapUpdate_ne _ _ _ _ hreq]; exact hreg
              · exact harr'.trans harr
              · intro r' hr'ne
                by_cases hr'dst : r' = dst
                · subst hr'dst; rw [mapUpdate_eq]; intro hc; cases hc; exact hane rfl
                · rw [mapUpdate_ne _ _ _ _ hr'dst]; exact hnoalias r' hr'ne
              · change ∀ s, (updateRc H a0 RcState.inc).constCache s ≠ some a
                rw [hcc']; exact hnocache
        · intro r a hreg
          have hna : (rcDup H a0).nextAddr = H.nextAddr := by
            unfold rcDup updateRc; cases H.arrs a0 <;> rfl
          rw [hna]
          by_cases hreq : r = dst
          · subst hreq; rw [mapUpdate_eq] at hreg; cases hreg; exact hrwf src a0 hsrc
          · rw [mapUpdate_ne _ _ _ _ hreq] at hreg; exact hrwf r a hreg
      | vInt n =>
        cases heval
        have ⟨hs', hrwf'⟩ := uniqSound_set_nonArr (dst := dst) (ov := some (.vInt n)) hrwf
          (uniqSound_weaken (k := src) hs) (fun _ hc => by cases hc)
        exact ⟨hs', hwf, hrwf'⟩
      | vDataPtr p =>
        cases heval
        have ⟨hs', hrwf'⟩ := uniqSound_set_nonArr (dst := dst) (ov := some (.vDataPtr p)) hrwf
          (uniqSound_weaken (k := src) hs) (fun _ hc => by cases hc)
        exact ⟨hs', hwf, hrwf'⟩
      | vNull =>
        cases heval
        have ⟨hs', hrwf'⟩ := uniqSound_set_nonArr (dst := dst) (ov := some .vNull) hrwf
          (uniqSound_weaken (k := src) hs) (fun _ hc => by cases hc)
        exact ⟨hs', hwf, hrwf'⟩

  | constCacheGet dst slot =>
    simp only [evalStmt] at heval
    cases hget : s1ConstCacheGet H slot with
    | none => rw [hget] at heval; cases heval
    | some res =>
      rcases res with ⟨H1, ca⟩
      rw [hget] at heval; cases heval
      have ⟨hwf', hna, hcalt, hcs_some⟩ := s1ConstCacheGet_preserves_wf hwf hget
      refine ⟨?_, hwf', ?_⟩
      · intro r hr
        simp only [stepUniq] at hr
        by_cases hreq : r = dst
        · subst hreq; rw [mapUpdate_eq] at hr; cases hr
        · rw [mapUpdate_ne _ _ _ _ hreq] at hr
          rcases hs r hr with ⟨a, hdr, hreg, harr, hrc, hsc, hnoalias, hnocache⟩
          have hane : a ≠ ca := fun hc => by subst hc; exact hnocache slot hcs_some
          have ⟨harr', hcc'⟩ : H'.arrs a = H.arrs a ∧ H'.constCache = H.constCache := by
            unfold s1ConstCacheGet at hget
            rw [hcs_some] at hget; dsimp only at hget
            cases hca : H.arrs ca with
            | none => rw [hca] at hget; cases hget
            | some chdr =>
              rw [hca] at hget; dsimp only at hget
              cases chrc : chdr.rc with
              | immortal => rw [chrc] at hget; cases hget; exact ⟨rfl, rfl⟩
              | live m =>
                rw [chrc] at hget; cases hget
                have ⟨h1, h2, _⟩ := updateRc_arrs_ne H ca a RcState.inc hane
                exact ⟨h1, h2⟩
          refine ⟨a, hdr, ?_, ?_, hrc, hsc, ?_, ?_⟩
          · rw [mapUpdate_ne _ _ _ _ hreq]; exact hreg
          · rw [harr']; exact harr
          · intro r' hr'ne
            by_cases hr'dst : r' = dst
            · subst hr'dst; rw [mapUpdate_eq]; intro hc; cases hc; exact hane rfl
            · rw [mapUpdate_ne _ _ _ _ hr'dst]; exact hnoalias r' hr'ne
          · rw [hcc']; exact hnocache
      · intro r a hreg
        rw [hna]
        by_cases hreq : r = dst
        · subst hreq; rw [mapUpdate_eq] at hreg; cases hreg; exact hcalt
        · rw [mapUpdate_ne _ _ _ _ hreq] at hreg; exact hrwf r a hreg

  | arrGet dst arrReg idx =>
    simp only [evalStmt] at heval
    cases hreg0 : env arrReg with
    | none => rw [hreg0] at heval; cases heval
    | some v =>
      rw [hreg0] at heval
      cases v with
      | vArr a0 =>
        dsimp only at heval
        cases hval : arrGet H a0 idx with
        | none => rw [hval] at heval; cases heval
        | some n =>
          rw [hval] at heval; cases heval
          have ⟨hs', hrwf'⟩ := uniqSound_set_nonArr (dst := dst) (ov := some (.vInt n)) hrwf hs
            (fun _ hc => by cases hc)
          exact ⟨hs', hwf, hrwf'⟩
      | vInt _ => cases heval
      | vDataPtr _ => cases heval
      | vNull => cases heval

  | arrSet dst arrReg idx val elideCow =>
    simp only [evalStmt] at heval
    cases hreg0 : env arrReg with
    | none => rw [hreg0] at heval; cases heval
    | some v =>
      rw [hreg0] at heval
      cases v with
      | vArr a0 =>
        cases elideCow with
        | true =>
          simp only [checkCowElide] at hchk
          simp only [↓reduceIte] at heval
          cases hset : arrSetElided H a0 idx val with
          | none => rw [hset] at heval; cases heval
          | some res =>
            rcases res with ⟨H1, a'⟩
            rw [hset] at heval; cases heval
            have hwf' := arrSetElided_preserves_wf hwf hset
            have ⟨harrs, haeq, hna, hcc⟩ := arrSetElided_preserves_arrs hset
            subst haeq
            have ⟨hs', hrwf'⟩ := uniqSound_transfer_same_arrs (dst := dst) hrwf hs hreg0 harrs hna hcc
            exact ⟨hs', hwf', hrwf'⟩
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at heval
          cases hset : arrSetCow H a0 idx val with
          | none => rw [hset] at heval; cases heval
          | some res =>
            rcases res with ⟨H1, a'⟩
            rw [hset] at heval; cases heval
            have ⟨hwf', _⟩ := arrSetCow_preserves_wf hwf hset
            unfold arrSetCow at hset
            cases ha0 : H.arrs a0 with
            | none => rw [ha0] at hset; cases hset
            | some hdr0 =>
              rw [ha0] at hset; dsimp only at hset
              by_cases hlt : idx < hdr0.len
              · simp only [hlt, ↓reduceIte] at hset
                cases hb0 : H.bufs hdr0.data with
                | none => rw [hb0] at hset; cases hset
                | some buf0 =>
                  rw [hb0] at hset; dsimp only at hset
                  by_cases huniq0 : hdr0.isUniqueOwned = true
                  · simp only [huniq0, ↓reduceIte] at hset
                    cases hset
                    have ⟨hs', hrwf'⟩ := uniqSound_transfer_same_arrs (dst := dst) hrwf hs hreg0 rfl rfl rfl
                    exact ⟨hs', hwf', hrwf'⟩
                  · simp only [huniq0] at hset
                    cases hset
                    refine ⟨?_, hwf', ?_⟩
                    · intro r hr
                      simp only [stepUniq] at hr
                      by_cases hreq : r = dst
                      · subst hreq; rw [mapUpdate_eq] at hr
                        rcases hs arrReg hr with ⟨a, hdr, hreg, harr, hrc, hsc, _, _⟩
                        rw [hreg0] at hreg; cases hreg
                        rw [ha0] at harr; cases harr
                        have hcontra := (ArrHeader.isUniqueOwned_iff hdr0).mpr ⟨hrc, hsc⟩
                        exact absurd hcontra huniq0
                      · rw [mapUpdate_ne _ _ _ _ hreq] at hr
                        by_cases hra : r = arrReg
                        · subst hra; rw [mapUpdate_eq] at hr; cases hr
                        · rw [mapUpdate_ne _ _ _ _ hra] at hr
                          rcases hs r hr with ⟨a, hdr, hreg, harr, hrc, hsc, hnoalias, hnocache⟩
                          have hane_new : a ≠ H.nextAddr := Nat.ne_of_lt (hwf.addr_lt_next harr)
                          have hane_a0 : a ≠ a0 := fun hc => by subst hc; exact hnoalias arrReg (Ne.symm hra) hreg0
                          refine ⟨a, hdr, ?_, ?_, hrc, hsc, ?_, hnocache⟩
                          · rw [mapUpdate_ne _ _ _ _ hreq, mapUpdate_ne _ _ _ _ hra]; exact hreg
                          · dsimp only
                            rw [mapUpdate_ne _ _ _ _ hane_new, mapUpdate_ne _ _ _ _ hane_a0]; exact harr
                          · intro r' hr'ne
                            by_cases hr'dst : r' = dst
                            · subst hr'dst; rw [mapUpdate_eq]; intro hc; cases hc; exact hane_new rfl
                            · rw [mapUpdate_ne _ _ _ _ hr'dst]
                              by_cases hr'a : r' = arrReg
                              · subst hr'a; rw [mapUpdate_eq]; intro hc; cases hc
                              · rw [mapUpdate_ne _ _ _ _ hr'a]; exact hnoalias r' hr'ne
                    · intro r a hreg
                      dsimp only
                      by_cases hreq : r = dst
                      · subst hreq; rw [mapUpdate_eq] at hreg; cases hreg; exact Nat.lt_succ_self _
                      · rw [mapUpdate_ne _ _ _ _ hreq] at hreg
                        by_cases hra : r = arrReg
                        · subst hra; rw [mapUpdate_eq] at hreg; cases hreg
                        · rw [mapUpdate_ne _ _ _ _ hra] at hreg
                          exact Nat.lt_succ_of_lt (hrwf r a hreg)
              · simp [hlt] at hset
      | vInt _ => cases heval
      | vDataPtr _ => cases heval
      | vNull => cases heval

  | dropReg r0 =>
    simp only [evalStmt] at heval
    cases hreg0 : env r0 with
    | none => rw [hreg0] at heval; cases heval
    | some v =>
      rw [hreg0] at heval
      cases v with
      | vArr a0 =>
        cases heval
        have hwf' := rcDrop_preserves_wf H a0 hwf
        refine ⟨?_, hwf', ?_⟩
        · intro r hr
          simp only [stepUniq] at hr
          by_cases hreq : r = r0
          · subst hreq; rw [mapUpdate_eq] at hr; cases hr
          · rw [mapUpdate_ne _ _ _ _ hreq] at hr
            rcases hs r hr with ⟨a, hdr, hreg, harr, hrc, hsc, hnoalias, hnocache⟩
            have hane : a ≠ a0 := fun hc => by subst hc; exact hnoalias r0 (Ne.symm hreq) hreg0
            have ⟨harr', hcc', _⟩ := updateRc_arrs_ne H a0 a RcState.dec hane
            refine ⟨a, hdr, ?_, ?_, hrc, hsc, ?_, ?_⟩
            · rw [mapUpdate_ne _ _ _ _ hreq]; exact hreg
            · exact harr'.trans harr
            · intro r' hr'ne
              by_cases hr'0 : r' = r0
              · subst hr'0; rw [mapUpdate_eq]; intro hc; cases hc
              · rw [mapUpdate_ne _ _ _ _ hr'0]; exact hnoalias r' hr'ne
            · change ∀ s, (updateRc H a0 RcState.dec).constCache s ≠ some a
              rw [hcc']; exact hnocache
        · intro r a hreg
          have hna : (rcDrop H a0).nextAddr = H.nextAddr := by
            unfold rcDrop updateRc; cases H.arrs a0 <;> rfl
          rw [hna]
          by_cases hreq : r = r0
          · subst hreq; rw [mapUpdate_eq] at hreg; cases hreg
          · rw [mapUpdate_ne _ _ _ _ hreq] at hreg; exact hrwf r a hreg
      | vInt _ =>
        cases heval
        have ⟨hs', hrwf'⟩ := uniqSound_set_nonArr (dst := r0) (ov := none) hrwf hs
          (fun _ hc => by cases hc)
        exact ⟨hs', hwf, hrwf'⟩
      | vDataPtr _ =>
        cases heval
        have ⟨hs', hrwf'⟩ := uniqSound_set_nonArr (dst := r0) (ov := none) hrwf hs
          (fun _ hc => by cases hc)
        exact ⟨hs', hwf, hrwf'⟩
      | vNull =>
        cases heval
        have ⟨hs', hrwf'⟩ := uniqSound_set_nonArr (dst := r0) (ov := none) hrwf hs
          (fun _ hc => by cases hc)
        exact ⟨hs', hwf, hrwf'⟩

  | callExternal dst arg =>
    simp only [evalStmt] at heval
    cases hreg0 : env arg with
    | none => rw [hreg0] at heval; cases heval
    | some v =>
      rw [hreg0] at heval
      cases v with
      | vArr a0 =>
        cases heval
        have hwf' := rcDup_preserves_wf H a0 hwf
        refine ⟨?_, hwf', ?_⟩
        · intro r hr
          simp only [stepUniq] at hr
          by_cases hreq : r = dst
          · subst hreq; rw [mapUpdate_eq] at hr; cases hr
          · rw [mapUpdate_ne _ _ _ _ hreq] at hr
            by_cases hrarg : r = arg
            · subst hrarg; rw [mapUpdate_eq] at hr; cases hr
            · rw [mapUpdate_ne _ _ _ _ hrarg] at hr
              rcases hs r hr with ⟨a, hdr, hreg, harr, hrc, hsc, hnoalias, hnocache⟩
              have hane : a ≠ a0 := fun hc => by subst hc; exact hnoalias arg (Ne.symm hrarg) hreg0
              have ⟨harr', hcc', _⟩ := updateRc_arrs_ne H a0 a RcState.inc hane
              refine ⟨a, hdr, ?_, ?_, hrc, hsc, ?_, ?_⟩
              · rw [mapUpdate_ne _ _ _ _ hreq]; exact hreg
              · exact harr'.trans harr
              · intro r' hr'ne
                by_cases hr'dst : r' = dst
                · subst hr'dst; rw [mapUpdate_eq]; intro hc; cases hc
                · rw [mapUpdate_ne _ _ _ _ hr'dst]; exact hnoalias r' hr'ne
              · change ∀ s, (updateRc H a0 RcState.inc).constCache s ≠ some a
                rw [hcc']; exact hnocache
        · intro r a hreg
          have hna : (rcDup H a0).nextAddr = H.nextAddr := by
            unfold rcDup updateRc; cases H.arrs a0 <;> rfl
          rw [hna]
          by_cases hreq : r = dst
          · subst hreq; rw [mapUpdate_eq] at hreg; cases hreg
          · rw [mapUpdate_ne _ _ _ _ hreq] at hreg; exact hrwf r a hreg
      | vInt _ =>
        cases heval
        have ⟨hs', hrwf'⟩ := uniqSound_set_nonArr (dst := dst) (ov := some (.vInt 0)) hrwf
          (uniqSound_weaken (k := arg) hs) (fun _ hc => by cases hc)
        exact ⟨hs', hwf, hrwf'⟩
      | vDataPtr _ =>
        cases heval
        have ⟨hs', hrwf'⟩ := uniqSound_set_nonArr (dst := dst) (ov := some (.vInt 0)) hrwf
          (uniqSound_weaken (k := arg) hs) (fun _ hc => by cases hc)
        exact ⟨hs', hwf, hrwf'⟩
      | vNull =>
        cases heval
        have ⟨hs', hrwf'⟩ := uniqSound_set_nonArr (dst := dst) (ov := some (.vInt 0)) hrwf
          (uniqSound_weaken (k := arg) hs) (fun _ hc => by cases hc)
        exact ⟨hs', hwf, hrwf'⟩

/-- Single-step COW-elision soundness:
    if a statement `s` passes `checkCowElide u s = true` under `UniqSound H env u`,
    executing `s` produces the EXACT same result as executing `stripCowElide s` (full dynamic COW). -/
theorem static_cow_elision_step_sound (H : Heap) (env : RegEnv) (u : UniqEnv) (s : Stmt)
    (hs : UniqSound H env u)
    (hchk : checkCowElide u s = true) :
    evalStmt H env s = evalStmt H env (stripCowElide s) := by
  cases s with
  | arrSet dst arrReg idx val elideCow =>
    cases elideCow with
    | false => rfl
    | true =>
      simp only [checkCowElide] at hchk
      rcases hs arrReg hchk with ⟨a, hdr, hreg, harr, hrc, hsc, _, _⟩
      simp only [stripCowElide, evalStmt, hreg, ↓reduceIte, Bool.false_eq_true]
      rw [arrSetCow_eq_arrSetElided_of_unique H a hdr idx val harr hrc hsc]
  | allocArr _ _ => rfl
  | moveReg _ _ => rfl
  | dupReg _ _ => rfl
  | constCacheGet _ _ => rfl
  | arrGet _ _ _ => rfl
  | dropReg _ => rfl
  | callExternal _ _ => rfl

/-- Multi-step block COW-elision soundness:
    for ANY block `ss` passing `checkCowElideBlock u ss = true` from a well-formed,
    uniqueness-sound state, evaluating the COW-elided block produces the EXACT same
    final `Option (Heap × RegEnv)` as evaluating the unoptimized dynamic-COW block! -/
theorem static_cow_elision_block_sound (ss : List Stmt) :
    ∀ (H : Heap) (env : RegEnv) (u : UniqEnv),
      HeapWF H →
      RegEnvWF H env →
      UniqSound H env u →
      checkCowElideBlock u ss = true →
      evalBlock H env ss = evalBlock H env (stripCowElideBlock ss) := by
  induction ss with
  | nil =>
    intro H env u _ _ _ _
    rfl
  | cons s rest ih =>
    intro H env u hwf hrwf hs hchk
    simp only [checkCowElideBlock, Bool.and_eq_true] at hchk
    rcases hchk with ⟨hchk_s, hchk_rest⟩
    have hstep_eq := static_cow_elision_step_sound H env u s hs hchk_s
    simp only [stripCowElideBlock, List.map_cons, evalBlock]
    rw [← hstep_eq]
    cases heval : evalStmt H env s with
    | none => rfl
    | some st =>
      rcases st with ⟨H', env'⟩
      have ⟨hs', hwf', hrwf'⟩ := stepUniq_preserves_sound hwf hrwf hs hchk_s heval
      exact ih H' env' (stepUniq u s) hwf' hrwf' hs' hchk_rest


/-! ============================================================================
    Part 4: CFG Dominator Tree, Loop-Invariant `arr->data`/`arr->len` & `s1_const_cache_get` Hoisting
    ============================================================================ -/

/-- Control-Flow Graph with designated entry block and successor relation. -/
structure Cfg where
  entry : BlockId
  succs : BlockId → List BlockId

/-- Inductive CFG path `Path cfg src dst trace` where `trace` records all visited blocks
    from `src` to `dst` inclusive. -/
inductive Path (cfg : Cfg) : BlockId → BlockId → List BlockId → Prop where
  | refl (b : BlockId) : Path cfg b b [b]
  | step {a b c : BlockId} {tr : List BlockId}
      (hedge : b ∈ cfg.succs a)
      (hrest : Path cfg b c tr) :
      Path cfg a c (a :: tr)

theorem Path.head_mem {cfg : Cfg} {a b : BlockId} {tr : List BlockId}
    (hp : Path cfg a b tr) : a ∈ tr := by
  cases hp with
  | refl => exact List.Mem.head _
  | step _ _ => exact List.Mem.head _

theorem Path.last_mem {cfg : Cfg} {a b : BlockId} {tr : List BlockId}
    (hp : Path cfg a b tr) : b ∈ tr := by
  induction hp with
  | refl => exact List.Mem.head _
  | step _ _ ih => exact List.Mem.tail _ ih

/-- Split a path at any intermediate node `d ∈ tr`, yielding a prefix path `a → d`. -/
theorem Path.prefix_to {cfg : Cfg} {a b d : BlockId} {tr : List BlockId}
    (hp : Path cfg a b tr) (hmem : d ∈ tr) :
    ∃ tr₁, Path cfg a d tr₁ ∧ (∀ x, x ∈ tr₁ → x ∈ tr) := by
  induction hp with
  | refl =>
    cases hmem with
    | head => exact ⟨[_], Path.refl _, fun _ hx => hx⟩
    | tail _ hnil => cases hnil
  | step hedge hrest ih =>
    cases hmem with
    | head =>
      exact ⟨[_], Path.refl _, fun x hx => by
        cases hx with
        | head => exact List.Mem.head _
        | tail _ hnil => cases hnil⟩
    | tail _ htail =>
      rcases ih htail with ⟨tr₁, hp₁, hsub⟩
      refine ⟨_ :: tr₁, Path.step hedge hp₁, fun x hx => ?_⟩
      cases hx with
      | head => exact List.Mem.head _
      | tail _ hxt => exact List.Mem.tail _ (hsub x hxt)

/-- Semantic CFG dominance: `d` dominates `b` iff every path from `cfg.entry` to `b`
    contains `d`. -/
def Dominates (cfg : Cfg) (d b : BlockId) : Prop :=
  ∀ tr, Path cfg cfg.entry b tr → d ∈ tr

theorem dominates_refl (cfg : Cfg) (b : BlockId) : Dominates cfg b b := by
  intro tr hp
  exact hp.last_mem

theorem dominates_entry (cfg : Cfg) (b : BlockId) : Dominates cfg cfg.entry b := by
  intro tr hp
  exact hp.head_mem

theorem dominates_trans {cfg : Cfg} {a b c : BlockId}
    (hab : Dominates cfg a b) (hbc : Dominates cfg b c) :
    Dominates cfg a c := by
  intro tr hp
  have hb_in : b ∈ tr := hbc tr hp
  rcases hp.prefix_to hb_in with ⟨tr₁, hp₁, hsub⟩
  exact hsub a (hab tr₁ hp₁)

/-- Verified immediate-dominator map (`ir_dom_dominates` in `ir_dom.zed`):
    every immediate dominator `idom b = some p` is semantically a dominator of `b`. -/
def IdomValid (cfg : Cfg) (idom : BlockId → Option BlockId) : Prop :=
  ∀ b p, idom b = some p → Dominates cfg p b

/-- Fuel-bounded dominator-tree walk matching `ir_dom_dominates(d, b)` in `ir_dom.zed`. -/
def idomWalk (idom : BlockId → Option BlockId) : Nat → BlockId → BlockId → Bool
  | 0, d, b => d == b
  | fuel + 1, d, b =>
    if d == b then true
    else
      match idom b with
      | none => false
      | some p => idomWalk idom fuel d p

/-- Soundness of the dominator-tree walk `idomWalk`:
    if `IdomValid cfg idom` and `idomWalk idom fuel d b = true`, then `Dominates cfg d b`. -/
theorem idomWalk_implies_dominates {cfg : Cfg} {idom : BlockId → Option BlockId}
    (hvalid : IdomValid cfg idom) :
    ∀ fuel d b, idomWalk idom fuel d b = true → Dominates cfg d b := by
  intro fuel
  induction fuel with
  | zero =>
    intro d b h
    simp only [idomWalk, beq_iff_eq] at h
    subst h
    exact dominates_refl cfg d
  | succ k ih =>
    intro d b h
    unfold idomWalk at h
    by_cases heq : d = b
    · subst heq; exact dominates_refl cfg d
    · have hbeq : (d == b) = false := beq_false_of_ne heq
      rw [hbeq] at h
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      cases hp : idom b with
      | none => rw [hp] at h; cases h
      | some p =>
        rw [hp] at h
        have hdp := ih d p h
        have hpb := hvalid b p hp
        exact dominates_trans hdp hpb

/-- Natural loop structure mirroring `NatLoop` in `ir_opt_licm_arr.zed`:
    `preheader` dominates `header`, and `header` dominates every block in `body`. -/
structure NatLoop (cfg : Cfg) where
  preheader : BlockId
  header : BlockId
  body : BlockId → Bool
  preDomHdr : Dominates cfg preheader header
  hdrDomBody : ∀ b, body b = true → Dominates cfg header b

/-- Preheader dominance over the entire loop body (transitivity in the dominator tree). -/
theorem NatLoop.preDomBody {cfg : Cfg} (lp : NatLoop cfg) {b : BlockId} (hb : lp.body b = true) :
    Dominates cfg lp.preheader b :=
  dominates_trans lp.preDomHdr (lp.hdrDomBody b hb)

/-- Hoisted flat-array header descriptor (`arr->data`, `arr->len`) cached in the loop preheader. -/
structure HoistedArrDesc where
  data : DataPtr
  len : Nat
  deriving DecidableEq, Repr

/-- Extract the flat-array descriptor from `H.arrs a` in the dominating preheader. -/
def loadArrDesc (H : Heap) (a : Addr) : Option HoistedArrDesc :=
  match H.arrs a with
  | none => none
  | some hdr => some ⟨hdr.data, hdr.len⟩

/-- Hoisted element read using preheader-cached `(data, len)` without touching `H.arrs a`. -/
def hoistedElemGet (H : Heap) (desc : HoistedArrDesc) (idx : Nat) : Option Int :=
  if idx < desc.len then
    match H.bufs desc.data with
    | none => none
    | some buf => buf.elems[idx]?
  else
    none

/-- Hoisted in-place element write using preheader-cached `(data, len)` without touching `H.arrs a`. -/
def hoistedElemSet (H : Heap) (desc : HoistedArrDesc) (idx : Nat) (v : Int) : Option Heap :=
  if idx < desc.len then
    match H.bufs desc.data with
    | none => none
    | some buf =>
      some { H with bufs := mapUpdate H.bufs desc.data (some ⟨listSet buf.elems idx v⟩) }
  else
    none

/-- Exact equivalence between hoisted element read and full `arrGet` whenever `H.arrs a`
    still matches the preheader descriptor `(desc.data, desc.len)`. -/
theorem hoistedElemGet_eq_arrGet {H : Heap} {a : Addr} {hdr : ArrHeader} {desc : HoistedArrDesc}
    (idx : Nat)
    (harr : H.arrs a = some hdr)
    (hdata : hdr.data = desc.data)
    (hlen : hdr.len = desc.len) :
    hoistedElemGet H desc idx = arrGet H a idx := by
  unfold hoistedElemGet arrGet
  rw [harr]; dsimp only
  rw [hdata, hlen]

/-- Exact equivalence between hoisted in-place write and `arrSetElided` whenever `H.arrs a`
    matches the preheader descriptor `(desc.data, desc.len)`. -/
theorem hoistedElemSet_eq_arrSetElided {H : Heap} {a : Addr} {hdr : ArrHeader} {desc : HoistedArrDesc}
    (idx : Nat) (v : Int)
    (harr : H.arrs a = some hdr)
    (hdata : hdr.data = desc.data)
    (hlen : hdr.len = desc.len) :
    (hoistedElemSet H desc idx v).map (fun H' => (H', a)) = arrSetElided H a idx v := by
  unfold hoistedElemSet arrSetElided
  rw [harr]; dsimp only
  rw [hdata, hlen]
  by_cases hlt : idx < desc.len
  · simp only [hlt, ↓reduceIte]
    cases H.bufs desc.data <;> rfl
  · simp [hlt]

/-- Descriptor-preservation predicate for a loop body transition `step : Nat → Heap → Option Heap`:
    every iteration preserves the `S1Arr` header's `data` pointer and `len` for array `a`. -/
def LoopPreservesArrDesc (a : Addr) (step : Nat → Heap → Option Heap) : Prop :=
  ∀ k H H' hdr,
    H.arrs a = some hdr →
    step k H = some H' →
    ∃ hdr', H'.arrs a = some hdr' ∧ hdr'.data = hdr.data ∧ hdr'.len = hdr.len

/-- Execute a loop body `step` for `n` iterations starting at iteration index `k0`. -/
def runLoopSteps (step : Nat → Heap → Option Heap) : Nat → Nat → Heap → Option Heap
  | _, 0, H => some H
  | k0, n + 1, H =>
    match step k0 H with
    | none => none
    | some H' => runLoopSteps step (k0 + 1) n H'

/-- Loop-invariant descriptor hoisting theorem:
    if `loadArrDesc H0 a = some desc` in the dominating preheader and every loop iteration
    satisfies `LoopPreservesArrDesc a step`, then after ANY number `n` of iterations,
    `H_n.arrs a` STILL has the exact same `(data, len)` descriptor, and `hoistedElemGet`
    returns the EXACT same element as `arrGet`! -/
theorem hoist_arr_desc_loop_invariant (a : Addr) (step : Nat → Heap → Option Heap)
    (hpres : LoopPreservesArrDesc a step) :
    ∀ n k0 H0 Hn desc,
      loadArrDesc H0 a = some desc →
      runLoopSteps step k0 n H0 = some Hn →
      (∃ hdrn, Hn.arrs a = some hdrn ∧ hdrn.data = desc.data ∧ hdrn.len = desc.len) ∧
      (∀ idx, hoistedElemGet Hn desc idx = arrGet Hn a idx) := by
  intro n
  induction n with
  | zero =>
    intro k0 H0 Hn desc hload hrun
    simp only [runLoopSteps] at hrun; cases hrun
    unfold loadArrDesc at hload
    cases harr : H0.arrs a with
    | none => rw [harr] at hload; cases hload
    | some hdr =>
      rw [harr] at hload; cases hload
      refine ⟨⟨hdr, rfl, rfl, rfl⟩, fun idx => ?_⟩
      exact hoistedElemGet_eq_arrGet idx harr rfl rfl
  | succ m ih =>
    intro k0 H0 Hn desc hload hrun
    simp only [runLoopSteps] at hrun
    cases hstep : step k0 H0 with
    | none => rw [hstep] at hrun; cases hrun
    | some H1 =>
      rw [hstep] at hrun; dsimp only at hrun
      unfold loadArrDesc at hload
      cases harr0 : H0.arrs a with
      | none => rw [harr0] at hload; cases hload
      | some hdr0 =>
        rw [harr0] at hload; cases hload
        rcases hpres k0 H0 H1 hdr0 harr0 hstep with ⟨hdr1, harr1, hdata1, hlen1⟩
        have hload1 : loadArrDesc H1 a = some ⟨hdr0.data, hdr0.len⟩ := by
          unfold loadArrDesc; rw [harr1]; dsimp only; rw [hdata1, hlen1]
        exact ih (k0 + 1) H1 Hn ⟨hdr0.data, hdr0.len⟩ hload1 hrun

/-- Non-aliasing descriptor preservation for in-place COW-elided writes:
    a loop body that performs `arrSetElided` on ANY array `dst` preserves `a`'s descriptor
    (even when `dst = a`). -/
theorem arrSetElided_preserves_arrDesc (a dst : Addr) (idxFn : Nat → Nat) (valFn : Nat → Heap → Int) :
    LoopPreservesArrDesc a (fun k H => (arrSetElided H dst (idxFn k) (valFn k H)).map Prod.fst) := by
  intro k H H' hdr harr hstep
  dsimp only at hstep
  cases hset : arrSetElided H dst (idxFn k) (valFn k H) with
  | none => rw [hset] at hstep; cases hstep
  | some res =>
    rcases res with ⟨H1, a1⟩
    rw [hset] at hstep; cases hstep
    have ⟨harrs, _, _, _⟩ := arrSetElided_preserves_arrs hset
    exact ⟨hdr, by rw [harrs]; exact harr, rfl, rfl⟩

/-- Non-aliasing element immutability across an `n`-iteration write loop on `dst ≠ src`:
    if `dst` has `sharedCow = false` and `dst ≠ src`, then mutating `dst` in place for `n`
    iterations NEVER modifies any element of `src`! -/
theorem non_aliasing_loop_preserves_src_elems (src dst : Addr)
    (idxFn : Nat → Nat) (valFn : Nat → Heap → Int) (hne : src ≠ dst) :
    ∀ n k0 H0 Hn dhdr,
      HeapWF H0 →
      H0.arrs dst = some dhdr →
      dhdr.sharedCow = false →
      runLoopSteps (fun k H => (arrSetElided H dst (idxFn k) (valFn k H)).map Prod.fst) k0 n H0 = some Hn →
      HeapWF Hn ∧ (∀ j, arrGet Hn src j = arrGet H0 src j) := by
  intro n
  induction n with
  | zero =>
    intro k0 H0 Hn dhdr hwf _ _ hrun
    simp only [runLoopSteps] at hrun; cases hrun
    exact ⟨hwf, fun _ => rfl⟩
  | succ m ih =>
    intro k0 H0 Hn dhdr hwf hdarr hsc hrun
    simp only [runLoopSteps] at hrun
    cases hset : arrSetElided H0 dst (idxFn k0) (valFn k0 H0) with
    | none => rw [hset] at hrun; cases hrun
    | some res =>
      rcases res with ⟨H1, a1⟩
      rw [hset] at hrun
      have hwf1 := arrSetElided_preserves_wf hwf hset
      have ⟨harrs1, _, _, _⟩ := arrSetElided_preserves_arrs hset
      have hdarr1 : H1.arrs dst = some dhdr := by rw [harrs1]; exact hdarr
      have ⟨hwfn, hrest⟩ := ih (k0 + 1) H1 Hn dhdr hwf1 hdarr1 hsc hrun
      refine ⟨hwfn, fun j => ?_⟩
      rw [hrest j]
      exact arrSetElided_preserves_other_arr hwf hdarr hsc hset hne

/-- Unhoisted per-iteration `s1_const_cache_get(slot)` + `arrGet` loop semantics. -/
def runConstCacheLoopUnhoisted (slot : ConstSlot) (idxFn : Nat → Nat) :
    Nat → Nat → Heap → Int → Option (Heap × Int)
  | _, 0, H, acc => some (H, acc)
  | k0, n + 1, H, acc =>
    match s1ConstCacheGet H slot with
    | none => none
    | some (H1, a) =>
      match arrGet H1 a (idxFn k0) with
      | none => none
      | some v => runConstCacheLoopUnhoisted slot idxFn (k0 + 1) n H1 (acc + v)

/-- Hoisted `s1_const_cache_get(slot)` + hoisted `(data, len)` loop body. -/
def runConstCacheLoopBodyHoisted (desc : HoistedArrDesc) (idxFn : Nat → Nat) :
    Nat → Nat → Heap → Int → Option (Heap × Int)
  | _, 0, H, acc => some (H, acc)
  | k0, n + 1, H, acc =>
    match hoistedElemGet H desc (idxFn k0) with
    | none => none
    | some v => runConstCacheLoopBodyHoisted desc idxFn (k0 + 1) n H (acc + v)

/-- Hoisted `s1_const_cache_get(slot)` + hoisted `(data, len)` loop with preheader load. -/
def runConstCacheLoopHoisted (slot : ConstSlot) (idxFn : Nat → Nat)
    (k0 n : Nat) (H : Heap) (acc : Int) : Option (Heap × Int) :=
  match s1ConstCacheGet H slot with
  | none => none
  | some (H1, a) =>
    match loadArrDesc H1 a with
    | none => none
    | some desc => runConstCacheLoopBodyHoisted desc idxFn k0 n H1 acc

/-- Exact semantic equivalence of hoisted vs unhoisted immortal `s1_const_cache_get` +
    `(arr->data, arr->len)` hoisting across any `n` iterations. -/
theorem hoist_immortal_const_cache_get_sound (slot : ConstSlot) (idxFn : Nat → Nat)
    (H : Heap) (a : Addr) (hdr : ArrHeader)
    (hcs : H.constCache slot = some a)
    (harr : H.arrs a = some hdr)
    (himm : hdr.rc = .immortal) :
    ∀ n k0 acc,
      runConstCacheLoopHoisted slot idxFn k0 n H acc =
      runConstCacheLoopUnhoisted slot idxFn k0 n H acc := by
  have hpure : s1ConstCacheGet H slot = some (H, a) :=
    s1ConstCacheGet_immortal_pure H slot a hdr hcs harr himm
  have hdesc : loadArrDesc H a = some ⟨hdr.data, hdr.len⟩ := by
    unfold loadArrDesc; rw [harr]
  have hbody : ∀ n k0 acc,
      runConstCacheLoopBodyHoisted ⟨hdr.data, hdr.len⟩ idxFn k0 n H acc =
      runConstCacheLoopUnhoisted slot idxFn k0 n H acc := by
    intro n
    induction n with
    | zero => intro k0 acc; rfl
    | succ m ih =>
      intro k0 acc
      unfold runConstCacheLoopBodyHoisted runConstCacheLoopUnhoisted
      rw [hpure]; dsimp only
      rw [hoistedElemGet_eq_arrGet (idxFn k0) harr rfl rfl]
      cases arrGet H a (idxFn k0) with
      | none => rfl
      | some v => exact ih (k0 + 1) (acc + v)
  intro n k0 acc
  unfold runConstCacheLoopHoisted
  rw [hpure]; dsimp only
  rw [hdesc]; dsimp only
  exact hbody n k0 acc


/-! ============================================================================
    Part 5: End-to-End Combined Soundness Theorem
    (Static Uniqueness COW Elision + Dominator-Tree LICM + Immortal Const-Cache Hoisting)
    ============================================================================ -/

/-- Unoptimized baseline fused array-transform loop:
    at every iteration `k < n`:
    1. Calls `s1_const_cache_get(slot)` to obtain the constant source array `src`.
    2. Loads `src[k]` via full header lookup `arrGet`.
    3. Applies transform `f` and stores into `dst[k]` via full dynamic COW `arrSetCow`. -/
def runFusedTransformBaseline (slot : ConstSlot) (f : Int → Int) :
    Nat → Nat → Heap → Addr → Option (Heap × Addr)
  | _, 0, H, dst => some (H, dst)
  | k0, n + 1, H, dst =>
    match s1ConstCacheGet H slot with
    | none => none
    | some (H1, src) =>
      match arrGet H1 src k0 with
      | none => none
      | some v =>
        match arrSetCow H1 dst k0 (f v) with
        | none => none
        | some (H2, dst') => runFusedTransformBaseline slot f (k0 + 1) n H2 dst'

/-- Optimized fused array-transform loop body:
    uses preheader-hoisted `srcDesc` and `dstDesc`, zero per-iteration `s1_const_cache_get`,
    zero per-iteration `S1Arr` header loads, and zero dynamic COW checks (`hoistedElemSet`). -/
def runFusedTransformOptBody (srcDesc dstDesc : HoistedArrDesc) (f : Int → Int) :
    Nat → Nat → Heap → Option Heap
  | _, 0, H => some H
  | k0, n + 1, H =>
    match hoistedElemGet H srcDesc k0 with
    | none => none
    | some v =>
      match hoistedElemSet H dstDesc k0 (f v) with
      | none => none
      | some H1 => runFusedTransformOptBody srcDesc dstDesc f (k0 + 1) n H1

/-- Optimized fused array-transform loop with dominating preheader hoisting. -/
def runFusedTransformOptimized (slot : ConstSlot) (f : Int → Int)
    (k0 n : Nat) (H : Heap) (dst : Addr) : Option (Heap × Addr) :=
  match s1ConstCacheGet H slot with
  | none => none
  | some (H1, src) =>
    match loadArrDesc H1 src, loadArrDesc H1 dst with
    | some srcDesc, some dstDesc =>
      (runFusedTransformOptBody srcDesc dstDesc f k0 n H1).map (fun H' => (H', dst))
    | _, _ => none

/-- Master End-to-End Soundness Theorem:
    Given a well-formed heap `H` with:
    - an immortal cached constant array `src` at `H.constCache slot = some src` (`srcHdr.rc = .immortal`),
    - a statically unique destination array `dst` (`dstHdr.rc = .live 1`, `dstHdr.sharedCow = false`),
    - a CFG natural loop `lp` whose preheader dominates every block in `lp.body`,
    then:
    1. `src ≠ dst` holds automatically (immortal vs `rc = .live 1` cannot alias!),
    2. `srcHdr.data ≠ dstHdr.data` holds automatically (via `BufDisjoint`!),
    3. The preheader dominates every block in `lp.body`, and
    4. Executing `runFusedTransformOptimized` produces the **EXACT same final `(Heap, Addr)`**
       as `runFusedTransformBaseline` for any `n`! -/
theorem arr_uniq_cow_elide_and_dom_hoist_sound
    {cfg : Cfg} (lp : NatLoop cfg)
    (slot : ConstSlot) (f : Int → Int)
    (H : Heap) (src dst : Addr) (srcHdr dstHdr : ArrHeader)
    (hwf : HeapWF H)
    (hcs : H.constCache slot = some src)
    (hsrc : H.arrs src = some srcHdr)
    (himm : srcHdr.rc = .immortal)
    (hdst : H.arrs dst = some dstHdr)
    (hdrc : dstHdr.rc = .live 1)
    (hdsc : dstHdr.sharedCow = false) :
    src ≠ dst ∧
    srcHdr.data ≠ dstHdr.data ∧
    (∀ b, lp.body b = true → Dominates cfg lp.preheader b) ∧
    (∀ n k0,
      runFusedTransformOptimized slot f k0 n H dst =
      runFusedTransformBaseline slot f k0 n H dst) := by
  have hne : src ≠ dst := fun hc => by
    subst hc; rw [hsrc] at hdst; cases hdst; rw [himm] at hdrc; cases hdrc
  have hdata_ne : srcHdr.data ≠ dstHdr.data :=
    Ne.symm (hwf.bufDisjoint dst src dstHdr srcHdr hdst hsrc (Ne.symm hne) hdsc)
  have hdom : ∀ b, lp.body b = true → Dominates cfg lp.preheader b :=
    fun b hb => lp.preDomBody hb
  refine ⟨hne, hdata_ne, hdom, ?_⟩
  have hpure0 := s1ConstCacheGet_immortal_pure H slot src srcHdr hcs hsrc himm
  have hdesc_src : loadArrDesc H src = some ⟨srcHdr.data, srcHdr.len⟩ := by
    unfold loadArrDesc; rw [hsrc]
  have hdesc_dst : loadArrDesc H dst = some ⟨dstHdr.data, dstHdr.len⟩ := by
    unfold loadArrDesc; rw [hdst]
  have hbody : ∀ n k0 Hk,
      HeapWF Hk →
      Hk.constCache slot = some src →
      Hk.arrs src = some srcHdr →
      Hk.arrs dst = some dstHdr →
      (runFusedTransformOptBody ⟨srcHdr.data, srcHdr.len⟩ ⟨dstHdr.data, dstHdr.len⟩ f k0 n Hk).map
        (fun H' => (H', dst)) =
      runFusedTransformBaseline slot f k0 n Hk dst := by
    intro n
    induction n with
    | zero => intro k0 Hk _ _ _ _; rfl
    | succ m ih =>
      intro k0 Hk hwfk hcsk hsrck hdstk
      have hpurek := s1ConstCacheGet_immortal_pure Hk slot src srcHdr hcsk hsrck himm
      unfold runFusedTransformOptBody runFusedTransformBaseline
      rw [hpurek]; dsimp only
      rw [hoistedElemGet_eq_arrGet k0 hsrck rfl rfl]
      cases arrGet Hk src k0 with
      | none => rfl
      | some v =>
        dsimp only
        rw [arrSetCow_eq_arrSetElided_of_unique Hk dst dstHdr k0 (f v) hdstk hdrc hdsc]
        have hset_eq := hoistedElemSet_eq_arrSetElided (H := Hk) (a := dst) (hdr := dstHdr)
          (desc := ⟨dstHdr.data, dstHdr.len⟩) k0 (f v) hdstk rfl rfl
        cases hhs : hoistedElemSet Hk ⟨dstHdr.data, dstHdr.len⟩ k0 (f v) with
        | none =>
          rw [hhs] at hset_eq
          simp only [Option.map_none] at hset_eq
          rw [← hset_eq]
          rfl
        | some Hk1 =>
          rw [hhs] at hset_eq
          simp only [Option.map_some] at hset_eq
          rw [← hset_eq]
          dsimp only
          have hwf1 := arrSetElided_preserves_wf hwfk hset_eq.symm
          have ⟨harrs1, _, _, hcc1⟩ := arrSetElided_preserves_arrs hset_eq.symm
          exact ih (k0 + 1) Hk1 hwf1 (by rw [hcc1]; exact hcsk)
            (by rw [harrs1]; exact hsrck) (by rw [harrs1]; exact hdstk)
  intro n k0
  unfold runFusedTransformOptimized
  rw [hpure0]; dsimp only
  rw [hdesc_src, hdesc_dst]; dsimp only
  exact hbody n k0 H hwf hcs hsrc hdst


/-! ============================================================================
    Part 6: Executable Decidable Negative-Control Counterexample Theorems (`¬ ...`)
    ============================================================================ -/

/-- Helper: construct a concrete heap with a single array at address `0` and buffer `0`. -/
private def mkSingleArrHeap (rc : RcState) (elems : List Int) (sharedCow : Bool)
    (inCache : Bool) : Heap :=
  { arrs := mapUpdate (fun _ => none) 0 (some ⟨rc, 0, elems.length, elems.length, sharedCow, true⟩)
    bufs := mapUpdate (fun _ => none) 0 (some ⟨elems⟩)
    nextAddr := 1
    nextBuf := 1
    constCache := if inCache then mapUpdate (fun _ => none) 0 (some 0) else (fun _ => none) }

/-- Helper: construct a concrete heap with two arrays sharing the same backing buffer `0`
    (`sharedCow = true`). -/
private def mkSharedBufHeap (elems : List Int) : Heap :=
  let arrs1 := mapUpdate (fun _ => none) 0 (some ⟨.live 1, 0, elems.length, elems.length, true, true⟩)
  let arrs2 := mapUpdate arrs1 1 (some ⟨.live 1, 0, elems.length, elems.length, true, true⟩)
  { arrs := arrs2
    bufs := mapUpdate (fun _ => none) 0 (some ⟨elems⟩)
    nextAddr := 2
    nextBuf := 1
    constCache := fun _ => none }

/-- Negative Control 1: Dropping `rc == 1` (`rc = 2` aliased array) makes COW elision UNSOUND!
    `arrSetElided` corrupts the alias's observable value at index 0 (`99 ≠ 10`), whereas
    dynamic `arrSetCow` preserves the alias's original element `10`. -/
theorem neg_ctrl_cow_elide_with_rc2_corrupts_alias :
    let H := mkSingleArrHeap (.live 2) [10, 20] false false
    let obsElided := (arrSetElided H 0 0 99).bind (fun p => arrGet p.1 0 0)
    let obsCow    := (arrSetCow    H 0 0 99).bind (fun p => arrGet p.1 0 0)
    obsElided = some 99 ∧ obsCow = some 10 ∧ obsElided ≠ obsCow := by
  decide

/-- Negative Control 2: Dropping non-immortal check (`rc = .immortal` const-cache array)
    makes COW elision UNSOUND! Eliding COW mutates the global constant cache in place (`77 ≠ 5`). -/
theorem neg_ctrl_cow_elide_immortal_corrupts_const_cache :
    let H := mkSingleArrHeap .immortal [5, 6] false true
    let obsElided := (arrSetElided H 0 0 77).bind (fun p =>
      (s1ConstCacheGet p.1 0).bind (fun q => arrGet q.1 q.2 0))
    let obsCow := (arrSetCow H 0 0 77).bind (fun p =>
      (s1ConstCacheGet p.1 0).bind (fun q => arrGet q.1 q.2 0))
    obsElided = some 77 ∧ obsCow = some 5 ∧ obsElided ≠ obsCow := by
  decide

/-- Negative Control 3: Dropping `sharedCow = false` makes COW elision UNSOUND even when `rc == 1`!
    Mutating array `0` in place corrupts distinct array `1` sharing buffer `0` (`42 ≠ 1`). -/
theorem neg_ctrl_cow_elide_with_shared_cow_corrupts_other_arr :
    let H := mkSharedBufHeap [1, 2, 3]
    let obsElided := (arrSetElided H 0 0 42).bind (fun p => arrGet p.1 1 0)
    let obsCow    := (arrSetCow    H 0 0 42).bind (fun p => arrGet p.1 1 0)
    obsElided = some 42 ∧ obsCow = some 1 ∧ obsElided ≠ obsCow := by
  decide

/-- Negative Control 4: `dupReg` invalidates static uniqueness; bypassing `checkCowElide`
    after `dupReg` diverges from dynamic COW on the aliased register `r0`! -/
theorem neg_ctrl_dup_invalidates_uniqueness_and_elision_diverges :
    let progElided : List Stmt :=
      [ .allocArr 0 [10, 20]
      , .dupReg 1 0
      , .arrSet 2 1 0 99 true ]
    let progCow := stripCowElideBlock progElided
    let gatePassed := checkCowElideBlock UniqEnv.empty progElided
    let obsElided := (evalBlock Heap.empty RegEnv.empty progElided).bind (fun st =>
      match st.2 0 with | some (.vArr a) => arrGet st.1 a 0 | _ => none)
    let obsCow := (evalBlock Heap.empty RegEnv.empty progCow).bind (fun st =>
      match st.2 0 with | some (.vArr a) => arrGet st.1 a 0 | _ => none)
    gatePassed = false ∧ obsElided = some 99 ∧ obsCow = some 10 ∧ obsElided ≠ obsCow := by
  decide

/-- Negative Control 5: Hoisting `arr->data` / `arr->len` across a reallocating `arrPushCow`
    (`len == cap`) is UNSOUND! The hoisted descriptor stays stale at `len = 2` (`none`),
    while unhoisted `arrGet` on the new array reads the pushed element `30`. -/
theorem neg_ctrl_hoist_desc_across_realloc_push_stale :
    let H0 := mkSingleArrHeap (.live 1) [10, 20] false false
    let desc0 := loadArrDesc H0 0
    let res := arrPushCow H0 0 30
    let obsHoisted := (desc0.bind fun d => res.bind fun p => hoistedElemGet p.1 d 2)
    let obsFresh   := res.bind fun p => arrGet p.1 p.2 2
    obsHoisted = none ∧ obsFresh = some 30 ∧ obsHoisted ≠ obsFresh := by
  decide

/-- Negative Control 6: Hoisting `arr->data` across a slow-path COW clone (`rc = 2`) is UNSOUND!
    The hoisted descriptor reads the old uncloned buffer (`10`), whereas the updated array `a'`
    holds the new value (`88`). -/
theorem neg_ctrl_hoist_desc_across_cow_clone_stale :
    let H0 := mkSingleArrHeap (.live 2) [10, 20] false false
    let desc0 := loadArrDesc H0 0
    let res := arrSetCow H0 0 0 88
    let obsHoisted := (desc0.bind fun d => res.bind fun p => hoistedElemGet p.1 d 0)
    let obsFresh   := res.bind fun p => arrGet p.1 p.2 0
    obsHoisted = some 10 ∧ obsFresh = some 88 ∧ obsHoisted ≠ obsFresh := by
  decide

/-- Negative Control 7: Hoisting `s1_const_cache_get` on a NON-immortal (`rc = .live 1`)
    cache entry across a 2-iteration loop causes RC drift (`rc = .live 2` vs `rc = .live 3`)! -/
theorem neg_ctrl_hoist_non_immortal_const_cache_rc_drift :
    let H0 := mkSingleArrHeap (.live 1) [10, 20] false true
    let rcHoisted := (runConstCacheLoopHoisted 0 id 0 2 H0 0).bind
      (fun p => (p.1.arrs 0).map ArrHeader.rc)
    let rcUnhoisted := (runConstCacheLoopUnhoisted 0 id 0 2 H0 0).bind
      (fun p => (p.1.arrs 0).map ArrHeader.rc)
    rcHoisted = some (.live 2) ∧ rcUnhoisted = some (.live 3) ∧ rcHoisted ≠ rcUnhoisted := by
  decide

/-- Diamond CFG where entry `0` branches to `1` and `2`, both merging at `3`.
    Block `1` does NOT dominate block `3`. -/
private def diamondCfg : Cfg :=
  { entry := 0
    succs := fun b =>
      match b with
      | 0 => [1, 2]
      | 1 => [3]
      | 2 => [3]
      | _ => [] }

/-- Negative Control 8: In a diamond CFG, block `1` does NOT dominate merge block `3`
    (witnessed by the concrete path `0 → 2 → 3` bypassing `1`). -/
theorem neg_ctrl_non_dominating_block_does_not_dominate :
    ¬ Dominates diamondCfg 1 3 := by
  intro hdom
  have hp : Path diamondCfg 0 3 [0, 2, 3] :=
    Path.step (by decide) (Path.step (by decide) (Path.refl 3))
  have hmem : 1 ∈ [0, 2, 3] := hdom [0, 2, 3] hp
  simp at hmem


/-! ============================================================================
    Part 7: Executable Kernel-Checked Positive Witnesses & Zero-Trust Axiom Audit
    ============================================================================ -/

/-- Positive Witness 1: Valid unique allocation + move + COW-elided mutation passes
    `checkCowElideBlock` and matches dynamic COW on every element. -/
theorem witness_unique_move_cow_elide_exact :
    let prog : List Stmt :=
      [ .allocArr 0 [3, 6, 9]
      , .moveReg 1 0
      , .arrSet 2 1 1 60 true
      , .arrSet 3 2 2 90 true ]
    let gateOk := checkCowElideBlock UniqEnv.empty prog
    let readElided := (evalBlock Heap.empty RegEnv.empty prog).bind (fun st =>
      match st.2 3 with
      | some (.vArr a) => some (arrGet st.1 a 0, arrGet st.1 a 1, arrGet st.1 a 2)
      | _ => none)
    let readCow := (evalBlock Heap.empty RegEnv.empty (stripCowElideBlock prog)).bind (fun st =>
      match st.2 3 with
      | some (.vArr a) => some (arrGet st.1 a 0, arrGet st.1 a 1, arrGet st.1 a 2)
      | _ => none)
    gateOk = true ∧
    readElided = some (some 3, some 60, some 90) ∧
    readElided = readCow := by
  decide

/-- Positive Witness 2: Fused 4-iteration transform loop (`f x = x * 2 + 1`) reading an
    immortal `s1_const_cache_get` source `[1, 2, 3, 4]` and writing a unique destination
    `[0, 0, 0, 0]` via hoisted descriptors + elided COW matches the baseline identically. -/
theorem witness_fused_hoisted_cow_elided_loop_exact :
    let H0 : Heap :=
      { arrs := mapUpdate
                  (mapUpdate (fun _ => none) 0 (some ⟨.immortal, 0, 4, 4, false, true⟩))
                  1 (some ⟨.live 1, 1, 4, 4, false, true⟩)
        bufs := mapUpdate
                  (mapUpdate (fun _ => none) 0 (some ⟨[1, 2, 3, 4]⟩))
                  1 (some ⟨[0, 0, 0, 0]⟩)
        nextAddr := 2
        nextBuf := 2
        constCache := mapUpdate (fun _ => none) 0 (some 0) }
    let f : Int → Int := fun x => x * 2 + 1
    let resOpt  := runFusedTransformOptimized 0 f 0 4 H0 1
    let resBase := runFusedTransformBaseline  0 f 0 4 H0 1
    let elemsOpt := resOpt.bind (fun p =>
      some [arrGet p.1 p.2 0, arrGet p.1 p.2 1, arrGet p.1 p.2 2, arrGet p.1 p.2 3])
    let elemsBase := resBase.bind (fun p =>
      some [arrGet p.1 p.2 0, arrGet p.1 p.2 1, arrGet p.1 p.2 2, arrGet p.1 p.2 3])
    elemsOpt = some [some 3, some 5, some 7, some 9] ∧
    elemsOpt = elemsBase := by
  decide

/-- Positive Witness 3: Verified dominator-tree walk `idomWalk` on a 4-block natural loop
    (`0 = preheader`, `1 = header`, `2 = body`, `3 = latch`) confirms `0` dominates `2` and `3`. -/
theorem witness_dom_tree_walk_loop :
    let idom : BlockId → Option BlockId := fun b =>
      match b with
      | 1 => some 0
      | 2 => some 1
      | 3 => some 2
      | _ => none
    idomWalk idom 4 0 1 = true ∧
    idomWalk idom 4 0 2 = true ∧
    idomWalk idom 4 0 3 = true ∧
    idomWalk idom 4 2 0 = false := by
  decide

end ZedVerify.ArrUniqCowElideSound

/-! Zero-Trust Axiom Audit: every major theorem must depend ONLY on Lean core axioms
    (zero `sorryAx`, zero `Lean.ofReduceBool`, zero custom axioms). -/

/--
info: 'ZedVerify.ArrUniqCowElideSound.rcBalanced_unique_no_alias' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.ArrUniqCowElideSound.rcBalanced_unique_no_alias

/--
info: 'ZedVerify.ArrUniqCowElideSound.arrSetCow_eq_arrSetElided_of_unique' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.ArrUniqCowElideSound.arrSetCow_eq_arrSetElided_of_unique

/--
info: 'ZedVerify.ArrUniqCowElideSound.arrSetElided_preserves_other_arr' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.ArrUniqCowElideSound.arrSetElided_preserves_other_arr

/--
info: 'ZedVerify.ArrUniqCowElideSound.static_cow_elision_block_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.ArrUniqCowElideSound.static_cow_elision_block_sound

/--
info: 'ZedVerify.ArrUniqCowElideSound.idomWalk_implies_dominates' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.ArrUniqCowElideSound.idomWalk_implies_dominates

/--
info: 'ZedVerify.ArrUniqCowElideSound.hoist_arr_desc_loop_invariant' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.ArrUniqCowElideSound.hoist_arr_desc_loop_invariant

/--
info: 'ZedVerify.ArrUniqCowElideSound.hoist_immortal_const_cache_get_sound' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.ArrUniqCowElideSound.hoist_immortal_const_cache_get_sound

/--
info: 'ZedVerify.ArrUniqCowElideSound.arr_uniq_cow_elide_and_dom_hoist_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.ArrUniqCowElideSound.arr_uniq_cow_elide_and_dom_hoist_sound

/--
info: 'ZedVerify.ArrUniqCowElideSound.neg_ctrl_cow_elide_with_rc2_corrupts_alias' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.ArrUniqCowElideSound.neg_ctrl_cow_elide_with_rc2_corrupts_alias

/--
info: 'ZedVerify.ArrUniqCowElideSound.neg_ctrl_hoist_non_immortal_const_cache_rc_drift' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.ArrUniqCowElideSound.neg_ctrl_hoist_non_immortal_const_cache_rc_drift
