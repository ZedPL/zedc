/-
  ZedPL v0.9.1 ZABI v1 Lazy Singleton `DynLib.load` Idempotence & Once-Initialization Soundness
  Zero-trust standalone Lean 4 formalization (`Init` only, zero Mathlib, zero `sorry`/`admit`/`axiom`).

  Models concurrent and repeated `DynLib.load` calls across modular ZABI v1 backends
  under a CAS / once-lock state machine (`Uninitialized → Initializing owner → Initialized | Poisoned`)
  governing `__zed_zabi_v1_init` and verified `.zed_got` bindings.

  Mechanizes:
  1. At-most-once `__zed_zabi_v1_init` execution (`initCalls bid ≤ 1`) across arbitrary
     multi-thread interleavings.
  2. Monotonicity & permanence of `.Initialized` and fail-closed `.Poisoned` states.
  3. Identical verified GOT binding agreement across all concurrent and repeated loads.
  4. Strict idempotence of repeated `DynLib.load` once initialized (zero re-initialization).
  5. Mutual exclusion against concurrent contender hijacking and cross-backend isolation.
  6. Rejection theorems for invalid ABI version, tampered manifest digest, unlocked RELRO,
     and empty GOT tables, plus a negative-control counterexample proving that an
     unsynchronized loader suffers double-initialization and divergent GOT bindings.
-/

namespace ZedVerify.LazySingletonOnce

abbrev BackendId := Nat
abbrev ThreadId := Nat
abbrev ManifestDigest := Nat
abbrev Addr := Nat

/-- ZABI v1 protocol version constant. -/
def ZABI_V1_VERSION : Nat := 1

/-- Verified Global Offset Table (`.zed_got`) binding returned by `DynLib.load`. -/
structure GotBinding where
  backend        : BackendId
  abiVersion     : Nat
  manifestDigest : ManifestDigest
  gotRoot        : Addr
  slotCount      : Nat
  relroLocked    : Bool
  deriving DecidableEq, Repr

/-- Fail-closed initialization and verification errors for ZABI v1 dynamic libraries. -/
inductive InitError where
  | BackendIdMismatch (expected got : BackendId)
  | AbiVersionMismatch (got : Nat)
  | DigestMismatch (expected got : ManifestDigest)
  | EmptyGotTable
  | RelroNotLocked
  | InitFailed (code : Nat)
  deriving DecidableEq, Repr

/-- Per-backend lazy singleton once-cell lifecycle state. -/
inductive OnceState where
  | Uninitialized
  | Initializing (owner : ThreadId)
  | Initialized (binding : GotBinding)
  | Poisoned (err : InitError)
  deriving DecidableEq, Repr

/-- Pure verification gate applied to the GOT binding produced by `__zed_zabi_v1_init`. -/
def verifyBinding (expectedDigest : ManifestDigest) (bid : BackendId) (g : GotBinding) :
    Except InitError GotBinding :=
  if g.backend != bid then
    .error (.BackendIdMismatch bid g.backend)
  else if g.abiVersion != ZABI_V1_VERSION then
    .error (.AbiVersionMismatch g.abiVersion)
  else if g.manifestDigest != expectedDigest then
    .error (.DigestMismatch expectedDigest g.manifestDigest)
  else if g.slotCount == 0 then
    .error .EmptyGotTable
  else if !g.relroLocked then
    .error .RelroNotLocked
  else
    .ok g

/-- Predicate characterizing a fully verified ZABI v1 GOT binding. -/
def IsVerifiedBinding (expectedDigest : ManifestDigest) (bid : BackendId) (g : GotBinding) : Prop :=
  g.backend = bid ∧
  g.abiVersion = ZABI_V1_VERSION ∧
  g.manifestDigest = expectedDigest ∧
  g.slotCount > 0 ∧
  g.relroLocked = true

/-- Pointwise function update helper. -/
def updateFn {α β : Type} [DecidableEq α] (f : α → β) (k : α) (v : β) : α → β :=
  fun x => if x = k then v else f x

/-- Audit record of a `GotBinding` returned by `DynLib.load` to a calling thread. -/
structure LoadReturn where
  tid     : ThreadId
  bid     : BackendId
  binding : GotBinding
  deriving DecidableEq, Repr

/-- Global concurrent ZABI dynamic loader state. -/
structure LoaderState where
  expectedDigest : BackendId → ManifestDigest
  slots          : BackendId → OnceState
  initCalls      : BackendId → Nat
  published      : List LoadReturn

/-- Fresh loader state before any backend is loaded. -/
def LoaderState.initial (digests : BackendId → ManifestDigest) : LoaderState :=
  { expectedDigest := digests
    slots          := fun _ => .Uninitialized
    initCalls      := fun _ => 0
    published      := [] }

/-- Concurrent atomic operations in the `DynLib.load` protocol. -/
inductive LoadAction where
  /-- Thread `tid` calls `DynLib.load(bid)`: fast-path cache hit if initialized,
      atomic CAS `Uninitialized → Initializing tid` (invoking `__zed_zabi_v1_init`)
      if unloaded, or wait/fail-closed if initializing/poisoned. -/
  | tryLoad (tid : ThreadId) (bid : BackendId)
  /-- Owner thread `tid` finishes `__zed_zabi_v1_init` with candidate GOT binding `cand`,
      verifying it before publishing `.Initialized` or poisoning on error. -/
  | completeInit (tid : ThreadId) (bid : BackendId) (cand : GotBinding)
  /-- Owner thread `tid` reports a runtime failure from `__zed_zabi_v1_init`. -/
  | failInit (tid : ThreadId) (bid : BackendId) (code : Nat)
  deriving DecidableEq, Repr

/-- Single-step concurrent operational semantics of `DynLib.load`. -/
def step (st : LoaderState) (act : LoadAction) : LoaderState :=
  match act with
  | .tryLoad tid bid =>
      match st.slots bid with
      | .Uninitialized =>
          { st with
            slots     := updateFn st.slots bid (.Initializing tid)
            initCalls := updateFn st.initCalls bid (st.initCalls bid + 1) }
      | .Initializing _ =>
          -- Another thread owns initialization; caller waits without re-running init.
          st
      | .Initialized binding =>
          -- Fast-path singleton hit: return cached verified GOT binding with 0 init calls.
          { st with
            published := ⟨tid, bid, binding⟩ :: st.published }
      | .Poisoned _ =>
          -- Fail-closed: poisoned backend never re-initializes or publishes a binding.
          st
  | .completeInit tid bid cand =>
      match st.slots bid with
      | .Initializing owner =>
          if owner = tid then
            match verifyBinding (st.expectedDigest bid) bid cand with
            | .ok verified =>
                { st with
                  slots     := updateFn st.slots bid (.Initialized verified)
                  published := ⟨tid, bid, verified⟩ :: st.published }
            | .error err =>
                { st with
                  slots := updateFn st.slots bid (.Poisoned err) }
          else
            -- Non-owner contender cannot complete or hijack initialization.
            st
      | _ => st
  | .failInit tid bid code =>
      match st.slots bid with
      | .Initializing owner =>
          if owner = tid then
            { st with
              slots := updateFn st.slots bid (.Poisoned (.InitFailed code)) }
          else
            st
      | _ => st

/-- Execute a finite interleaved trace of concurrent `LoadAction`s. -/
def runTrace (st : LoaderState) : List LoadAction → LoaderState
  | [] => st
  | a :: rest => runTrace (step st a) rest

/-! ### Global Safety Invariant -/

/-- Exact accounting between a backend's `OnceState` and its `__zed_zabi_v1_init` call count. -/
def InitCountExact (st : LoaderState) : Prop :=
  ∀ bid,
    (st.slots bid = .Uninitialized → st.initCalls bid = 0) ∧
    (st.slots bid ≠ .Uninitialized → st.initCalls bid = 1)

/-- Every initialized slot holds a verified GOT binding for its backend and pinned digest. -/
def SlotsVerified (st : LoaderState) : Prop :=
  ∀ bid g, st.slots bid = .Initialized g → IsVerifiedBinding (st.expectedDigest bid) bid g

/-- Every published return value matches the current initialized singleton slot. -/
def PublishedMatchesSlot (st : LoaderState) : Prop :=
  ∀ r, r ∈ st.published → st.slots r.bid = .Initialized r.binding

/-- Combined inductive invariant for the ZABI v1 lazy singleton loader. -/
structure LoaderInv (st : LoaderState) : Prop where
  initExact   : InitCountExact st
  slotsVer    : SlotsVerified st
  pubMatches  : PublishedMatchesSlot st

/-! ### Helper Lemmas -/

theorem updateFn_eq {α β : Type} [DecidableEq α] (f : α → β) (k : α) (v : β) :
    updateFn f k v k = v := by
  simp [updateFn]

theorem updateFn_ne {α β : Type} [DecidableEq α] (f : α → β) {k x : α} (h : x ≠ k) (v : β) :
    updateFn f k v x = f x := by
  simp [updateFn, h]

theorem runTrace_append (st : LoaderState) (t1 t2 : List LoadAction) :
    runTrace st (t1 ++ t2) = runTrace (runTrace st t1) t2 := by
  induction t1 generalizing st with
  | nil => rfl
  | cons a rest ih => simp [runTrace, ih]

theorem step_preserves_expectedDigest (st : LoaderState) (act : LoadAction) :
    (step st act).expectedDigest = st.expectedDigest := by
  cases act with
  | tryLoad tid bid =>
      cases h : st.slots bid <;> simp [step, h]
  | completeInit tid bid cand =>
      cases h : st.slots bid with
      | Initializing owner =>
          by_cases heq : owner = tid
          · cases hv : verifyBinding (st.expectedDigest bid) bid cand <;>
              simp [step, h, heq, hv]
          · simp [step, h, heq]
      | Uninitialized => simp [step, h]
      | Initialized _ => simp [step, h]
      | Poisoned _ => simp [step, h]
  | failInit tid bid code =>
      cases h : st.slots bid with
      | Initializing owner =>
          by_cases heq : owner = tid <;> simp [step, h, heq]
      | Uninitialized => simp [step, h]
      | Initialized _ => simp [step, h]
      | Poisoned _ => simp [step, h]

theorem runTrace_preserves_expectedDigest (st : LoaderState) (trace : List LoadAction) :
    (runTrace st trace).expectedDigest = st.expectedDigest := by
  induction trace generalizing st with
  | nil => rfl
  | cons a rest ih =>
      simp only [runTrace, ih, step_preserves_expectedDigest]

/-! ### Theorem 1: Verification Gate Characterization -/

theorem verifyBinding_ok_iff (expectedDigest : ManifestDigest) (bid : BackendId) (g v : GotBinding) :
    verifyBinding expectedDigest bid g = .ok v ↔
      v = g ∧ IsVerifiedBinding expectedDigest bid g := by
  unfold verifyBinding IsVerifiedBinding
  by_cases h1 : g.backend = bid
  · by_cases h2 : g.abiVersion = ZABI_V1_VERSION
    · by_cases h3 : g.manifestDigest = expectedDigest
      · by_cases h4 : g.slotCount = 0
        · simp [h1, h2, h3, h4]
        · by_cases h5 : g.relroLocked = true
          · have hpos : g.slotCount > 0 := Nat.pos_of_ne_zero h4
            simp [h1, h2, h3, h4, h5, hpos]; exact eq_comm
          · simp [h1, h2, h3, h4, h5]
      · simp [h1, h2, h3]
    · simp [h1, h2]
  · simp [h1]

/-! ### Theorem 2 & 3: Inductive Invariant Preservation Across Arbitrary Interleavings -/

theorem initial_inv (digests : BackendId → ManifestDigest) :
    LoaderInv (LoaderState.initial digests) where
  initExact := fun _ => ⟨fun _ => rfl, fun h => False.elim (h rfl)⟩
  slotsVer := fun _ _ h => by cases h
  pubMatches := fun _ h => by cases h

theorem step_preserves_inv {st : LoaderState} (hinv : LoaderInv st) (act : LoadAction) :
    LoaderInv (step st act) := by
  cases act with
  | tryLoad tid bid =>
      cases hslot : st.slots bid with
      | Uninitialized =>
          simp only [step, hslot]
          constructor
          · intro b
            by_cases hb : b = bid
            · subst hb
              have h0 : st.initCalls b = 0 := (hinv.initExact b).1 hslot
              simp [updateFn_eq, h0]
            · simp [updateFn_ne _ hb]
              exact hinv.initExact b
          · intro b g hg
            by_cases hb : b = bid
            · subst hb; simp [updateFn_eq] at hg
            · simp [updateFn_ne _ hb] at hg
              exact hinv.slotsVer b g hg
          · intro r hr
            have hrb : st.slots r.bid = .Initialized r.binding := hinv.pubMatches r hr
            have hne : r.bid ≠ bid := by
              intro heq; rw [heq, hslot] at hrb; cases hrb
            simp [updateFn_ne _ hne, hrb]
      | Initializing owner =>
          simpa [step, hslot] using hinv
      | Initialized binding =>
          simp only [step, hslot]
          constructor
          · exact hinv.initExact
          · exact hinv.slotsVer
          · intro r hr
            rcases List.mem_cons.mp hr with rfl | hr'
            · exact hslot
            · exact hinv.pubMatches r hr'
      | Poisoned err =>
          simpa [step, hslot] using hinv
  | completeInit tid bid cand =>
      cases hslot : st.slots bid with
      | Uninitialized => simpa [step, hslot] using hinv
      | Initialized _ => simpa [step, hslot] using hinv
      | Poisoned _ => simpa [step, hslot] using hinv
      | Initializing owner =>
          by_cases heq : owner = tid
          · cases hv : verifyBinding (st.expectedDigest bid) bid cand with
            | error err =>
                simp only [step, hslot, heq, ↓reduceIte, hv]
                constructor
                · intro b
                  by_cases hb : b = bid
                  · subst hb
                    have h1 : st.initCalls b = 1 :=
                      (hinv.initExact b).2 (by rw [hslot]; intro h; cases h)
                    simp [updateFn_eq, h1]
                  · simp [updateFn_ne _ hb]
                    exact hinv.initExact b
                · intro b g hg
                  by_cases hb : b = bid
                  · subst hb; simp [updateFn_eq] at hg
                  · simp [updateFn_ne _ hb] at hg
                    exact hinv.slotsVer b g hg
                · intro r hr
                  have hrb : st.slots r.bid = .Initialized r.binding := hinv.pubMatches r hr
                  have hne : r.bid ≠ bid := by
                    intro hsame; rw [hsame, hslot] at hrb; cases hrb
                  simp [updateFn_ne _ hne, hrb]
            | ok verified =>
                simp only [step, hslot, heq, ↓reduceIte, hv]
                have ⟨hveq, hver⟩ := (verifyBinding_ok_iff _ _ _ _).mp hv
                subst hveq
                constructor
                · intro b
                  by_cases hb : b = bid
                  · subst hb
                    have h1 : st.initCalls b = 1 :=
                      (hinv.initExact b).2 (by rw [hslot]; intro h; cases h)
                    simp [updateFn_eq, h1]
                  · simp [updateFn_ne _ hb]
                    exact hinv.initExact b
                · intro b g hg
                  by_cases hb : b = bid
                  · subst hb
                    simp [updateFn_eq] at hg
                    subst hg
                    exact hver
                  · simp [updateFn_ne _ hb] at hg
                    exact hinv.slotsVer b g hg
                · intro r hr
                  rcases List.mem_cons.mp hr with rfl | hr'
                  · simp [updateFn_eq]
                  · have hrb : st.slots r.bid = .Initialized r.binding := hinv.pubMatches r hr'
                    have hne : r.bid ≠ bid := by
                      intro hsame; rw [hsame, hslot] at hrb; cases hrb
                    simp [updateFn_ne _ hne, hrb]
          · simpa [step, hslot, heq] using hinv
  | failInit tid bid code =>
      cases hslot : st.slots bid with
      | Uninitialized => simpa [step, hslot] using hinv
      | Initialized _ => simpa [step, hslot] using hinv
      | Poisoned _ => simpa [step, hslot] using hinv
      | Initializing owner =>
          by_cases heq : owner = tid
          · simp only [step, hslot, heq, ↓reduceIte]
            constructor
            · intro b
              by_cases hb : b = bid
              · subst hb
                have h1 : st.initCalls b = 1 :=
                  (hinv.initExact b).2 (by rw [hslot]; intro h; cases h)
                simp [updateFn_eq, h1]
              · simp [updateFn_ne _ hb]
                exact hinv.initExact b
            · intro b g hg
              by_cases hb : b = bid
              · subst hb; simp [updateFn_eq] at hg
              · simp [updateFn_ne _ hb] at hg
                exact hinv.slotsVer b g hg
            · intro r hr
              have hrb : st.slots r.bid = .Initialized r.binding := hinv.pubMatches r hr
              have hne : r.bid ≠ bid := by
                intro hsame; rw [hsame, hslot] at hrb; cases hrb
              simp [updateFn_ne _ hne, hrb]
          · simpa [step, hslot, heq] using hinv

theorem runTrace_preserves_inv {st : LoaderState} (hinv : LoaderInv st) (trace : List LoadAction) :
    LoaderInv (runTrace st trace) := by
  induction trace generalizing st with
  | nil => exact hinv
  | cons a rest ih => exact ih (step_preserves_inv hinv a)

/-! ### Theorem 4: At-Most-Once `__zed_zabi_v1_init` Execution -/

/-- Across any arbitrary concurrent or repeated trace of `DynLib.load` calls,
    `__zed_zabi_v1_init` is executed at most once per backend handle. -/
theorem init_at_most_once (digests : BackendId → ManifestDigest)
    (trace : List LoadAction) (bid : BackendId) :
    (runTrace (LoaderState.initial digests) trace).initCalls bid ≤ 1 := by
  have hinv := runTrace_preserves_inv (initial_inv digests) trace
  by_cases h : (runTrace (LoaderState.initial digests) trace).slots bid = .Uninitialized
  · have h0 := (hinv.initExact bid).1 h
    omega
  · have h1 := (hinv.initExact bid).2 h
    omega

/-! ### Theorem 5 & 6: Permanence of Initialized & Poisoned States -/

theorem initialized_step_permanent {st : LoaderState} {bid : BackendId} {g : GotBinding}
    (h : st.slots bid = .Initialized g) (act : LoadAction) :
    (step st act).slots bid = .Initialized g := by
  cases act with
  | tryLoad tid b =>
      by_cases hb : b = bid
      · subst hb; simp [step, h]
      · cases hs : st.slots b <;> simp [step, hs, updateFn_ne _ (Ne.symm hb), h]
  | completeInit tid b cand =>
      by_cases hb : b = bid
      · subst hb; simp [step, h]
      · cases hs : st.slots b with
        | Initializing owner =>
            by_cases heq : owner = tid
            · cases hv : verifyBinding (st.expectedDigest b) b cand <;>
                simp [step, hs, heq, hv, updateFn_ne _ (Ne.symm hb), h]
            · simp [step, hs, heq, h]
        | Uninitialized => simp [step, hs, h]
        | Initialized _ => simp [step, hs, h]
        | Poisoned _ => simp [step, hs, h]
  | failInit tid b code =>
      by_cases hb : b = bid
      · subst hb; simp [step, h]
      · cases hs : st.slots b with
        | Initializing owner =>
            by_cases heq : owner = tid <;>
              simp [step, hs, heq, updateFn_ne _ (Ne.symm hb), h]
        | Uninitialized => simp [step, hs, h]
        | Initialized _ => simp [step, hs, h]
        | Poisoned _ => simp [step, hs, h]

/-- Once a backend handle is initialized with verified binding `g`, it remains
    permanently bound to `g` across all future concurrent operations. -/
theorem initialized_permanent {st : LoaderState} {bid : BackendId} {g : GotBinding}
    (h : st.slots bid = .Initialized g) (trace : List LoadAction) :
    (runTrace st trace).slots bid = .Initialized g := by
  induction trace generalizing st with
  | nil => exact h
  | cons a rest ih => exact ih (initialized_step_permanent h a)

theorem poisoned_step_permanent {st : LoaderState} {bid : BackendId} {e : InitError}
    (h : st.slots bid = .Poisoned e) (act : LoadAction) :
    (step st act).slots bid = .Poisoned e := by
  cases act with
  | tryLoad tid b =>
      by_cases hb : b = bid
      · subst hb; simp [step, h]
      · cases hs : st.slots b <;> simp [step, hs, updateFn_ne _ (Ne.symm hb), h]
  | completeInit tid b cand =>
      by_cases hb : b = bid
      · subst hb; simp [step, h]
      · cases hs : st.slots b with
        | Initializing owner =>
            by_cases heq : owner = tid
            · cases hv : verifyBinding (st.expectedDigest b) b cand <;>
                simp [step, hs, heq, hv, updateFn_ne _ (Ne.symm hb), h]
            · simp [step, hs, heq, h]
        | Uninitialized => simp [step, hs, h]
        | Initialized _ => simp [step, hs, h]
        | Poisoned _ => simp [step, hs, h]
  | failInit tid b code =>
      by_cases hb : b = bid
      · subst hb; simp [step, h]
      · cases hs : st.slots b with
        | Initializing owner =>
            by_cases heq : owner = tid <;>
              simp [step, hs, heq, updateFn_ne _ (Ne.symm hb), h]
        | Uninitialized => simp [step, hs, h]
        | Initialized _ => simp [step, hs, h]
        | Poisoned _ => simp [step, hs, h]

/-- Fail-closed permanence: once a backend slot is poisoned by a verification or init
    error, it stays poisoned permanently and can never be overwritten or re-initialized. -/
theorem poisoned_permanent {st : LoaderState} {bid : BackendId} {e : InitError}
    (h : st.slots bid = .Poisoned e) (trace : List LoadAction) :
    (runTrace st trace).slots bid = .Poisoned e := by
  induction trace generalizing st with
  | nil => exact h
  | cons a rest ih => exact ih (poisoned_step_permanent h a)

/-! ### Theorem 7 & 8: Identical Verified GOT Bindings Across All Loads -/

/-- Any two concurrent or repeated `DynLib.load` calls for the same backend handle
    return the exact same `GotBinding`. -/
theorem concurrent_loads_identical_got (digests : BackendId → ManifestDigest)
    (trace : List LoadAction) {r1 r2 : LoadReturn}
    (hr1 : r1 ∈ (runTrace (LoaderState.initial digests) trace).published)
    (hr2 : r2 ∈ (runTrace (LoaderState.initial digests) trace).published)
    (hsame : r1.bid = r2.bid) :
    r1.binding = r2.binding := by
  have hinv := runTrace_preserves_inv (initial_inv digests) trace
  have h1 := hinv.pubMatches r1 hr1
  have h2 := hinv.pubMatches r2 hr2
  rw [hsame] at h1
  rw [h1] at h2
  injection h2

/-- Every GOT binding ever returned by `DynLib.load` satisfies all ZABI v1
    verification invariants (ABI v1, pinned manifest digest, non-empty GOT, RELRO locked). -/
theorem published_got_always_verified (digests : BackendId → ManifestDigest)
    (trace : List LoadAction) {r : LoadReturn}
    (hr : r ∈ (runTrace (LoaderState.initial digests) trace).published) :
    IsVerifiedBinding (digests r.bid) r.bid r.binding := by
  have hinv := runTrace_preserves_inv (initial_inv digests) trace
  have hslot := hinv.pubMatches r hr
  have hver := hinv.slotsVer r.bid r.binding hslot
  have hdig : (runTrace (LoaderState.initial digests) trace).expectedDigest = digests :=
    runTrace_preserves_expectedDigest (LoaderState.initial digests) trace
  simpa [hdig] using hver

/-! ### Theorem 9: Idempotence of Repeated `DynLib.load` -/

/-- Repeated `DynLib.load` on an already-initialized backend never mutates `slots`
    or `initCalls` and returns the exact same cached verified GOT binding. -/
theorem dynLibLoad_idempotent {st : LoaderState} {bid : BackendId} {g : GotBinding}
    (h : st.slots bid = .Initialized g) (tid : ThreadId) :
    (step st (.tryLoad tid bid)).slots = st.slots ∧
    (step st (.tryLoad tid bid)).initCalls = st.initCalls ∧
    (step st (.tryLoad tid bid)).published = ⟨tid, bid, g⟩ :: st.published := by
  simp [step, h]

/-- Iterated repeated loads by any list of threads on an initialized backend preserve
    `slots` and `initCalls` identically and every returned entry carries the same `g`. -/
theorem repeated_loads_preserve_state {st : LoaderState} {bid : BackendId} {g : GotBinding}
    (h : st.slots bid = .Initialized g) (tids : List ThreadId) :
    let st' := runTrace st (tids.map (fun t => LoadAction.tryLoad t bid))
    st'.slots = st.slots ∧ st'.initCalls = st.initCalls := by
  induction tids generalizing st with
  | nil => simp [runTrace]
  | cons t rest ih =>
      simp only [List.map_cons, runTrace]
      have hstep := dynLibLoad_idempotent h t
      have h' : (step st (.tryLoad t bid)).slots bid = .Initialized g := by
        rw [hstep.1]; exact h
      have hih := ih h'
      exact ⟨hih.1.trans hstep.1, hih.2.trans hstep.2.1⟩

/-! ### Theorem 10 & 11: Contender Mutual Exclusion & Backend Isolation -/

/-- While `owner` is running `__zed_zabi_v1_init`, a concurrent contender `other ≠ owner`
    cannot re-trigger init, cannot hijack `completeInit`, and cannot poison via `failInit`. -/
theorem contender_cannot_hijack {st : LoaderState} {bid : BackendId} {owner other : ThreadId}
    (h : st.slots bid = .Initializing owner) (hne : owner ≠ other)
    (cand : GotBinding) (code : Nat) :
    step st (.tryLoad other bid) = st ∧
    step st (.completeInit other bid cand) = st ∧
    step st (.failInit other bid code) = st := by
  simp [step, h, hne]

/-- Operations targeting backend `bid1` never alter `slots` or `initCalls` of any
    distinct backend `bid2 ≠ bid1`. -/
theorem backend_isolation (st : LoaderState) {bid1 bid2 : BackendId} (hne : bid2 ≠ bid1)
    (tid : ThreadId) (cand : GotBinding) (code : Nat) :
    ((step st (.tryLoad tid bid1)).slots bid2 = st.slots bid2 ∧
     (step st (.tryLoad tid bid1)).initCalls bid2 = st.initCalls bid2) ∧
    ((step st (.completeInit tid bid1 cand)).slots bid2 = st.slots bid2 ∧
     (step st (.completeInit tid bid1 cand)).initCalls bid2 = st.initCalls bid2) ∧
    ((step st (.failInit tid bid1 code)).slots bid2 = st.slots bid2 ∧
     (step st (.failInit tid bid1 code)).initCalls bid2 = st.initCalls bid2) := by
  refine ⟨?_, ?_, ?_⟩
  · cases hs : st.slots bid1 <;> simp [step, hs, updateFn_ne _ hne]
  · cases hs : st.slots bid1 with
    | Initializing owner =>
        by_cases heq : owner = tid
        · cases hv : verifyBinding (st.expectedDigest bid1) bid1 cand <;>
            simp [step, hs, heq, hv, updateFn_ne _ hne]
        · simp [step, hs, heq]
    | Uninitialized => simp [step, hs]
    | Initialized _ => simp [step, hs]
    | Poisoned _ => simp [step, hs]
  · cases hs : st.slots bid1 with
    | Initializing owner =>
        by_cases heq : owner = tid <;> simp [step, hs, heq, updateFn_ne _ hne]
    | Uninitialized => simp [step, hs]
    | Initialized _ => simp [step, hs]
    | Poisoned _ => simp [step, hs]

/-! ### Theorems 12–15: Rejection / Fail-Closed Counterexample Properties -/

/-- Completing initialization with a mismatched ZABI version poisons the slot and
    publishes zero GOT bindings. -/
theorem reject_bad_abi_version {st : LoaderState} {tid : ThreadId} {bid : BackendId}
    {cand : GotBinding} (hslot : st.slots bid = .Initializing tid)
    (hbid : cand.backend = bid) (habi : cand.abiVersion ≠ ZABI_V1_VERSION) :
    (step st (.completeInit tid bid cand)).slots bid =
      .Poisoned (.AbiVersionMismatch cand.abiVersion) ∧
    (step st (.completeInit tid bid cand)).published = st.published := by
  have hne : (cand.abiVersion != ZABI_V1_VERSION) = true := bne_iff_ne.mpr habi
  simp [step, hslot, verifyBinding, hbid, hne, updateFn_eq]

/-- Completing initialization with a tampered manifest digest poisons the slot and
    publishes zero GOT bindings. -/
theorem reject_tampered_digest {st : LoaderState} {tid : ThreadId} {bid : BackendId}
    {cand : GotBinding} (hslot : st.slots bid = .Initializing tid)
    (hbid : cand.backend = bid) (habi : cand.abiVersion = ZABI_V1_VERSION)
    (hdig : cand.manifestDigest ≠ st.expectedDigest bid) :
    (step st (.completeInit tid bid cand)).slots bid =
      .Poisoned (.DigestMismatch (st.expectedDigest bid) cand.manifestDigest) ∧
    (step st (.completeInit tid bid cand)).published = st.published := by
  have hne : (cand.manifestDigest != st.expectedDigest bid) = true := bne_iff_ne.mpr hdig
  simp [step, hslot, verifyBinding, hbid, habi, hne, updateFn_eq]

/-- Completing initialization with an unlocked `.zed_got` (RELRO not applied) poisons
    the slot and publishes zero GOT bindings. -/
theorem reject_unlocked_relro {st : LoaderState} {tid : ThreadId} {bid : BackendId}
    {cand : GotBinding} (hslot : st.slots bid = .Initializing tid)
    (hbid : cand.backend = bid) (habi : cand.abiVersion = ZABI_V1_VERSION)
    (hdig : cand.manifestDigest = st.expectedDigest bid)
    (hcnt : cand.slotCount ≠ 0) (hrelro : cand.relroLocked = false) :
    (step st (.completeInit tid bid cand)).slots bid = .Poisoned .RelroNotLocked ∧
    (step st (.completeInit tid bid cand)).published = st.published := by
  simp [step, hslot, verifyBinding, hbid, habi, hdig, hcnt, hrelro, updateFn_eq]

/-- Completing initialization with an empty GOT table (`slotCount = 0`) poisons the
    slot and publishes zero GOT bindings. -/
theorem reject_empty_got {st : LoaderState} {tid : ThreadId} {bid : BackendId}
    {cand : GotBinding} (hslot : st.slots bid = .Initializing tid)
    (hbid : cand.backend = bid) (habi : cand.abiVersion = ZABI_V1_VERSION)
    (hdig : cand.manifestDigest = st.expectedDigest bid)
    (hcnt : cand.slotCount = 0) :
    (step st (.completeInit tid bid cand)).slots bid = .Poisoned .EmptyGotTable ∧
    (step st (.completeInit tid bid cand)).published = st.published := by
  simp [step, hslot, verifyBinding, hbid, habi, hdig, hcnt, updateFn_eq]

/-! ### Theorem 16: Negative Control — Unsynchronized Loader Counterexample -/

/-- Naive unsynchronized loader state lacking the `Initializing` CAS guard. -/
structure UnsyncState where
  slot      : Option GotBinding
  initCalls : Nat
  published : List (ThreadId × GotBinding)
  deriving DecidableEq, Repr

/-- Naive race: a thread checks `slot == none` before any concurrent thread stores its
    result, allowing both threads to execute `__zed_zabi_v1_init` and return distinct GOTs. -/
def unsyncCheckAndInit (st : UnsyncState) (tid : ThreadId) (produced : GotBinding) : UnsyncState :=
  -- Without atomic CAS to `.Initializing`, two threads racing on `none` both enter init.
  { slot      := some produced
    initCalls := st.initCalls + 1
    published := (tid, produced) :: st.published }

/-- Negative-control counterexample: without the atomic `Initializing` once-lock guard,
    two concurrent threads racing on the same backend invoke `__zed_zabi_v1_init` twice
    (`initCalls = 2 > 1`) and return divergent GOT bindings (`got1 ≠ got2`). -/
theorem unsync_race_double_init_and_divergent_got :
    ∃ (got1 got2 : GotBinding) (stFinal : UnsyncState),
      got1 ≠ got2 ∧
      stFinal.initCalls = 2 ∧
      (1, got1) ∈ stFinal.published ∧
      (2, got2) ∈ stFinal.published := by
  let got1 : GotBinding := ⟨7, ZABI_V1_VERSION, 0xABCD, 0x1000, 16, true⟩
  let got2 : GotBinding := ⟨7, ZABI_V1_VERSION, 0xABCD, 0x2000, 16, true⟩
  let st0 : UnsyncState := ⟨none, 0, []⟩
  let st1 := unsyncCheckAndInit st0 1 got1
  let st2 := unsyncCheckAndInit st1 2 got2
  refine ⟨got1, got2, st2, ?_, rfl, ?_, ?_⟩
  · decide
  · simp [st2, st1, unsyncCheckAndInit]
  · simp [st2, unsyncCheckAndInit]

/-! ### Theorem 17: Concrete Concurrent Race Witness Under the Verified Loader -/

/-- Concrete multi-thread race witness:
    - Thread 1 acquires backend 7 (`__zed_zabi_v1_init` called once).
    - Thread 2 races with `tryLoad` (blocked) and attempts rogue `completeInit` (ignored).
    - Thread 1 completes with verified `goodGot`.
    - Thread 2 and Thread 3 perform repeated `tryLoad`s.
    Result: `initCalls 7 = 1`, and all three threads receive the exact same verified `goodGot`. -/
theorem concrete_concurrent_race_safe :
    let digests : BackendId → ManifestDigest := fun _ => 0xCAFE
    let goodGot : GotBinding := ⟨7, ZABI_V1_VERSION, 0xCAFE, 0x4000, 32, true⟩
    let rogueGot : GotBinding := ⟨7, ZABI_V1_VERSION, 0xCAFE, 0xDEAD, 32, true⟩
    let trace : List LoadAction :=
      [ .tryLoad 1 7
      , .tryLoad 2 7
      , .completeInit 2 7 rogueGot
      , .completeInit 1 7 goodGot
      , .tryLoad 2 7
      , .tryLoad 3 7 ]
    let stFinal := runTrace (LoaderState.initial digests) trace
    stFinal.initCalls 7 = 1 ∧
    stFinal.slots 7 = .Initialized goodGot ∧
    stFinal.published = [⟨3, 7, goodGot⟩, ⟨2, 7, goodGot⟩, ⟨1, 7, goodGot⟩] := by
  decide

end ZedVerify.LazySingletonOnce
