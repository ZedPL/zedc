/-
  Zero-Trust Lean 4.36.0 Formal Soundness Proofs (#308):
  HDL SDF Channel Token Conservation, Bounded Circular FIFO Reset/Push/Pop Safety,
  and Signed Verilog Literal Encoding (`-64'sdN`)
  Repository: ZedPL/zedc (pure-Zed self-hosted compiler)
  Module: verify/lean/HdlSdfFifoLiteralSound.lean

  Complete zero-import (`Init` only), zero-trust (`--trust=0 -DwarningAsError=true`),
  kernel-checked formal proofs (zero `sorry`, zero custom `axiom`, zero `admit`,
  zero `native_decide`, zero `unsafe`, zero `implemented_by`, zero `extern`,
  zero `partial`, zero `Lean.ofReduceBool`) proving three HDL backend pillars
  plus explicit fail-closed negative-control counterexamples:

    Part 1 — SDF Channel Token Conservation & Bounded Periodic Occupancy
      - Models static-shape SDF channels (`prod`, `cons`, `initTokens`, `rSrc`, `rDst`)
        matching `zed/backend/hdl_full/sdf_core.zed` & `sdf_sv_emit.zed`
      - Proves exact token conservation over arbitrary firing traces
      - Proves the SDF balance equation (`prod * rSrc = cons * rDst`) guarantees exact
        periodic token return (`cEnd = initTokens`) across 1 and `n` arbitrary periods
      - Proves bounded periodic FIFO occupancy (`0 ≤ count ≤ cap`) for every intermediate
        state of every period with `cap ≥ initTokens + rSrc * prod` (matching `sdf_core.zed`)
      - Proves Bluespec guarded atomic rule (`CAN_FIRE`) invariants preserve `0 ≤ count ≤ cap`

    Part 2 — Bounded Circular FIFO Reset / Push / Pop / PushPop Safety
      - Models a concrete hardware ring-buffer FIFO (`buf`, `head`, `tail`, `count`, `cap`)
        with ring-pointer invariant `WF` (`0 < cap`, `head < cap`, `tail < cap`,
        `count ≤ cap`, `(head + count) % cap = tail`)
      - Proves `reset` initializes `head = 0`, `tail = 0`, `count = 0`, satisfies `WF`,
        and abstracts to the empty queue `[]`
      - Proves guarded `push`, `pop`, and simultaneous same-cycle `pushPop` preserve `WF`,
        fail closed on overflow/underflow, and refine an exact mathematical FIFO queue
      - Proves multi-step trace safety over arbitrary sequences of `reset`/`push`/`pop`/`pushPop`

    Part 3 — Signed Verilog Literal Encoding (`-64'sdN`) & Two's-Complement Exactness
      - Models IEEE 1800-2017 §5.7.1 signed decimal Verilog literals (`W'sdN` / `-W'sdN`)
        matching `zed/selfhost/zedc_full/target_emit_hw.zed`
      - Proves base-10 decimal formatting/parsing round-trip `parseDec (fmtNat n) = some n`
      - Proves `fmtSignedVerilog64` formats `v < 0` as `"-64'sd<|v|>"` and `v ≥ 0` as
        `"64'sd<v>"` (never emitting invalid `"64'sd-..."`)
      - Proves exact 64-bit two's-complement preservation for all `v ∈ [-2^63, 2^63 - 1]`
        (including `INT64_MIN = -2^63` and `INT64_MAX = 2^63 - 1`), exact `BitVec 64`
        round-trip, and arbitrary-width `-W'sdN` generalization for all `w > 0`

    Part 4 — Explicit Fail-Closed Negative Controls (`¬ ...`), Executable Witnesses,
             and `#guard_msgs in #print axioms` Zero-Trust Verification

  Check with:
    lean --trust=0 -DwarningAsError=true verify/lean/HdlSdfFifoLiteralSound.lean
-/

namespace ZedVerify.HdlSdfFifoLiteralSound

/-! ============================================================================
    Part 1: SDF Channel Token Conservation & Bounded Periodic Occupancy
    ============================================================================ -/

/-- Static-shape SDF channel specification matching `zed/backend/hdl_full/sdf_core.zed`. -/
structure SdfChannel where
  prod       : Nat
  cons       : Nat
  initTokens : Nat
  rSrc       : Nat
  rDst       : Nat
  deriving DecidableEq, Repr

/-- SDF balance equation on a channel: `prod * r_src = cons * r_dst`. -/
def SdfChannel.balanced (ch : SdfChannel) : Prop :=
  ch.prod * ch.rSrc = ch.cons * ch.rDst

/-- Static bounded FIFO capacity synthesized by `sdf_core.zed`:
    `init_tokens + r_src * prod_rate`. -/
def SdfChannel.staticCap (ch : SdfChannel) : Nat :=
  ch.initTokens + ch.rSrc * ch.prod

/-- Single firing event on an SDF channel. -/
inductive SdfEvent where
  | fireSrc
  | fireDst
  deriving DecidableEq, Repr

/-- Count source actor firings in a trace. -/
def countSrc : List SdfEvent → Nat
  | [] => 0
  | .fireSrc :: rest => countSrc rest + 1
  | .fireDst :: rest => countSrc rest

/-- Count destination actor firings in a trace. -/
def countDst : List SdfEvent → Nat
  | [] => 0
  | .fireSrc :: rest => countDst rest
  | .fireDst :: rest => countDst rest + 1

theorem countSrc_append (xs ys : List SdfEvent) :
    countSrc (xs ++ ys) = countSrc xs + countSrc ys := by
  induction xs with
  | nil => simp [countSrc]
  | cons e rest ih =>
    cases e <;> simp [countSrc, ih] <;> omega

theorem countDst_append (xs ys : List SdfEvent) :
    countDst (xs ++ ys) = countDst xs + countDst ys := by
  induction xs with
  | nil => simp [countDst]
  | cons e rest ih =>
    cases e <;> simp [countDst, ih] <;> omega

/-- Single guarded firing step on an SDF channel (unbounded above, non-negative below). -/
def stepSdf (ch : SdfChannel) (count : Nat) : SdfEvent → Option Nat
  | .fireSrc => some (count + ch.prod)
  | .fireDst => if ch.cons ≤ count then some (count - ch.cons) else none

/-- Execute a firing trace on an SDF channel starting from `count`. -/
def runSdf (ch : SdfChannel) (count : Nat) : List SdfEvent → Option Nat
  | [] => some count
  | e :: rest =>
    match stepSdf ch count e with
    | none => none
    | some c' => runSdf ch c' rest

theorem runSdf_append (ch : SdfChannel) (c0 : Nat) (xs ys : List SdfEvent) :
    runSdf ch c0 (xs ++ ys) =
      match runSdf ch c0 xs with
      | none => none
      | some c1 => runSdf ch c1 ys := by
  induction xs generalizing c0 with
  | nil => simp [runSdf]
  | cons e rest ih =>
    simp only [List.cons_append, runSdf]
    cases h : stepSdf ch c0 e with
    | none => rfl
    | some c' => exact ih c'

/-- Exact token conservation law for any valid SDF firing trace:
    `c_end + dst_firings * cons = c_start + src_firings * prod`. -/
theorem sdf_trace_token_conservation (ch : SdfChannel) (c0 c1 : Nat) (tr : List SdfEvent)
    (hrun : runSdf ch c0 tr = some c1) :
    c1 + countDst tr * ch.cons = c0 + countSrc tr * ch.prod := by
  induction tr generalizing c0 with
  | nil =>
    simp [runSdf, countSrc, countDst] at hrun ⊢
    omega
  | cons e rest ih =>
    simp only [runSdf] at hrun
    cases e with
    | fireSrc =>
      simp only [stepSdf] at hrun
      have hrec := ih (c0 + ch.prod) hrun
      simp only [countSrc, countDst]
      have hmul : (countSrc rest + 1) * ch.prod = countSrc rest * ch.prod + ch.prod :=
        Nat.succ_mul (countSrc rest) ch.prod
      omega
    | fireDst =>
      by_cases hle : ch.cons ≤ c0
      · simp only [stepSdf, hle, ↓reduceIte] at hrun
        have hrec := ih (c0 - ch.cons) hrun
        simp only [countSrc, countDst]
        have hmul : (countDst rest + 1) * ch.cons = countDst rest * ch.cons + ch.cons :=
          Nat.succ_mul (countDst rest) ch.cons
        omega
      · simp [stepSdf, hle] at hrun

/-- Integer form of exact SDF token conservation:
    `c_end = c_start + src_firings * prod - dst_firings * cons`. -/
theorem sdf_trace_token_conservation_int (ch : SdfChannel) (c0 c1 : Nat) (tr : List SdfEvent)
    (hrun : runSdf ch c0 tr = some c1) :
    (c1 : Int) = (c0 : Int) + (countSrc tr * ch.prod : Nat) - (countDst tr * ch.cons : Nat) := by
  have h := sdf_trace_token_conservation ch c0 c1 tr hrun
  omega

/-- Exact periodic token conservation: under the SDF balance equation
    `prod * r_src = cons * r_dst`, any valid periodic schedule with `r_src` source firings
    and `r_dst` destination firings returns the channel to its exact initial token count. -/
theorem sdf_periodic_token_conservation (ch : SdfChannel) (tr : List SdfEvent) (cEnd : Nat)
    (hbal : ch.balanced)
    (hsrc : countSrc tr = ch.rSrc)
    (hdst : countDst tr = ch.rDst)
    (hrun : runSdf ch ch.initTokens tr = some cEnd) :
    cEnd = ch.initTokens := by
  have hcons := sdf_trace_token_conservation ch ch.initTokens cEnd tr hrun
  rw [hsrc, hdst] at hcons
  unfold SdfChannel.balanced at hbal
  have hmul1 : ch.rSrc * ch.prod = ch.prod * ch.rSrc := Nat.mul_comm ch.rSrc ch.prod
  have hmul2 : ch.rDst * ch.cons = ch.cons * ch.rDst := Nat.mul_comm ch.rDst ch.cons
  omega

/-- Repeat a periodic schedule `n` times. -/
def repeatTrace (n : Nat) (tr : List SdfEvent) : List SdfEvent :=
  match n with
  | 0 => []
  | k + 1 => tr ++ repeatTrace k tr

/-- Multi-period exact conservation: repeating a valid balanced periodic schedule `n` times
    always succeeds and returns to `ch.initTokens`. -/
theorem sdf_multi_period_conservation (ch : SdfChannel) (tr : List SdfEvent)
    (hbal : ch.balanced)
    (hsrc : countSrc tr = ch.rSrc)
    (hdst : countDst tr = ch.rDst)
    (hrun : ∃ cEnd, runSdf ch ch.initTokens tr = some cEnd) :
    ∀ n : Nat, runSdf ch ch.initTokens (repeatTrace n tr) = some ch.initTokens := by
  obtain ⟨cEnd, hcEnd⟩ := hrun
  have heq : cEnd = ch.initTokens :=
    sdf_periodic_token_conservation ch tr cEnd hbal hsrc hdst hcEnd
  rw [heq] at hcEnd
  intro n
  induction n with
  | zero => simp [repeatTrace, runSdf]
  | succ k ih =>
    simp only [repeatTrace, runSdf_append, hcEnd, ih]

/-- Predicate asserting that EVERY intermediate token occupancy along trace `tr`
    starting from `c0` remains within `0 ≤ c ≤ cap`. -/
def allStatesBounded (ch : SdfChannel) (cap : Nat) (c0 : Nat) : List SdfEvent → Prop
  | [] => c0 ≤ cap
  | e :: rest =>
    c0 ≤ cap ∧
    match stepSdf ch c0 e with
    | none => False
    | some c' => allStatesBounded ch cap c' rest

private theorem allStatesBounded_head (ch : SdfChannel) (cap c0 : Nat) (xs : List SdfEvent)
    (h : allStatesBounded ch cap c0 xs) : c0 ≤ cap := by
  cases xs with
  | nil => exact h
  | cons _ _ => exact h.1

private theorem allStatesBounded_mono (ch : SdfChannel) (cap1 cap2 c : Nat) (xs : List SdfEvent)
    (hle : cap1 ≤ cap2) (hbd : allStatesBounded ch cap1 c xs) :
    allStatesBounded ch cap2 c xs := by
  induction xs generalizing c with
  | nil =>
    simp only [allStatesBounded] at hbd ⊢
    omega
  | cons ev rs ihrs =>
    simp only [allStatesBounded] at hbd ⊢
    refine ⟨by omega, ?_⟩
    cases hst : stepSdf ch c ev with
    | none =>
      rw [hst] at hbd
      exact hbd.2
    | some c2 =>
      rw [hst] at hbd
      exact ihrs c2 hbd.2

theorem allStatesBounded_append (ch : SdfChannel) (cap c0 : Nat) (xs ys : List SdfEvent) :
    allStatesBounded ch cap c0 (xs ++ ys) ↔
      allStatesBounded ch cap c0 xs ∧
      match runSdf ch c0 xs with
      | none => False
      | some c1 => allStatesBounded ch cap c1 ys := by
  induction xs generalizing c0 with
  | nil =>
    simp only [List.nil_append, allStatesBounded, runSdf]
    exact ⟨fun h => ⟨allStatesBounded_head ch cap c0 ys h, h⟩, fun h => h.2⟩
  | cons e rest ih =>
    simp only [List.cons_append, allStatesBounded, runSdf]
    cases hstep : stepSdf ch c0 e with
    | none => simp
    | some c' =>
      simp only
      rw [ih c']
      exact ⟨fun ⟨hc0, hrest, hys⟩ => ⟨⟨hc0, hrest⟩, hys⟩,
             fun ⟨⟨hc0, hrest⟩, hys⟩ => ⟨hc0, hrest, hys⟩⟩

/-- Prefix upper-bound lemma: along any valid trace starting from `c0`, every intermediate
    state is bounded by `c0 + countSrc tr * ch.prod`. -/
theorem sdf_trace_all_states_bounded (ch : SdfChannel) (c0 cEnd : Nat) (tr : List SdfEvent)
    (hrun : runSdf ch c0 tr = some cEnd) :
    allStatesBounded ch (c0 + countSrc tr * ch.prod) c0 tr := by
  induction tr generalizing c0 with
  | nil =>
    simp [allStatesBounded, countSrc]
  | cons e rest ih =>
    simp only [runSdf] at hrun
    cases e with
    | fireSrc =>
      simp only [stepSdf] at hrun
      have hrec := ih (c0 + ch.prod) hrun
      simp only [allStatesBounded, stepSdf, countSrc]
      have hmul : (countSrc rest + 1) * ch.prod = countSrc rest * ch.prod + ch.prod :=
        Nat.succ_mul (countSrc rest) ch.prod
      have heq : c0 + (countSrc rest + 1) * ch.prod = (c0 + ch.prod) + countSrc rest * ch.prod := by
        omega
      rw [heq]
      exact ⟨by omega, hrec⟩
    | fireDst =>
      by_cases hle : ch.cons ≤ c0
      · simp only [stepSdf, hle, ↓reduceIte] at hrun
        have hrec := ih (c0 - ch.cons) hrun
        simp only [allStatesBounded, stepSdf, hle, ↓reduceIte, countSrc]
        exact ⟨by omega, allStatesBounded_mono ch _ _ _ rest (by omega) hrec⟩
      · simp [stepSdf, hle] at hrun

/-- Bounded periodic FIFO occupancy theorem:
    If a channel satisfies the SDF balance equation `prod * r_src = cons * r_dst`,
    and `tr` is any valid single-period schedule (`countSrc tr = r_src`, `countDst tr = r_dst`),
    then for EVERY period count `n : Nat` and EVERY capacity `cap ≥ initTokens + r_src * prod`,
    every intermediate FIFO occupancy along `repeatTrace n tr` satisfies `0 ≤ count ≤ cap`. -/
theorem sdf_balanced_periodic_fifo_bounded (ch : SdfChannel) (tr : List SdfEvent) (cap : Nat)
    (hbal : ch.balanced)
    (hsrc : countSrc tr = ch.rSrc)
    (hdst : countDst tr = ch.rDst)
    (hcap : ch.staticCap ≤ cap)
    (hrun : ∃ cEnd, runSdf ch ch.initTokens tr = some cEnd) :
    ∀ n : Nat, allStatesBounded ch cap ch.initTokens (repeatTrace n tr) := by
  obtain ⟨cEnd, hcEnd⟩ := hrun
  have hret : cEnd = ch.initTokens :=
    sdf_periodic_token_conservation ch tr cEnd hbal hsrc hdst hcEnd
  rw [hret] at hcEnd
  have h1 : allStatesBounded ch ch.staticCap ch.initTokens tr := by
    have hraw := sdf_trace_all_states_bounded ch ch.initTokens ch.initTokens tr hcEnd
    simpa [SdfChannel.staticCap, hsrc] using hraw
  have h1cap : allStatesBounded ch cap ch.initTokens tr :=
    allStatesBounded_mono ch ch.staticCap cap ch.initTokens tr hcap h1
  intro n
  induction n with
  | zero =>
    simp only [repeatTrace, allStatesBounded]
    unfold SdfChannel.staticCap at hcap
    omega
  | succ k ih =>
    simp only [repeatTrace]
    rw [allStatesBounded_append]
    exact ⟨h1cap, by simpa [hcEnd] using ih⟩

/-- Bluespec guarded atomic rule (`CAN_FIRE`) step on a bounded FIFO occupancy counter,
    matching `emit_sv_rules` in `zed/backend/hdl_full/sdf_sv_emit.zed`. -/
def stepGuardedFifo (ch : SdfChannel) (cap count : Nat) : SdfEvent → Option Nat
  | .fireSrc => if count + ch.prod ≤ cap then some (count + ch.prod) else none
  | .fireDst => if ch.cons ≤ count then some (count - ch.cons) else none

/-- Bluespec `CAN_FIRE` guard preserves `0 ≤ count ≤ cap` on every single transition. -/
theorem guarded_fifo_step_preserves_bounds (ch : SdfChannel) (cap count c' : Nat) (e : SdfEvent)
    (hbd : count ≤ cap)
    (hstep : stepGuardedFifo ch cap count e = some c') :
    c' ≤ cap := by
  cases e with
  | fireSrc =>
    by_cases hok : count + ch.prod ≤ cap
    · simp only [stepGuardedFifo, hok, ↓reduceIte, Option.some.injEq] at hstep
      omega
    · simp [stepGuardedFifo, hok] at hstep
  | fireDst =>
    by_cases hok : ch.cons ≤ count
    · simp only [stepGuardedFifo, hok, ↓reduceIte, Option.some.injEq] at hstep
      omega
    · simp [stepGuardedFifo, hok] at hstep


/-! ============================================================================
    Part 2: Bounded Circular FIFO Reset / Push / Pop / PushPop Safety
    ============================================================================ -/

/-- Hardware circular ring-buffer FIFO state with capacity `cap`. -/
structure RingFifo (α : Type) (cap : Nat) where
  buf   : Nat → α
  head  : Nat
  tail  : Nat
  count : Nat

/-- Hardware ring-buffer well-formedness invariant:
    non-zero capacity, pointers in `[0, cap)`, occupancy in `[0, cap]`,
    and exact circular pointer relation `(head + count) % cap = tail`. -/
def RingFifo.WF {α : Type} {cap : Nat} (f : RingFifo α cap) : Prop :=
  0 < cap ∧ f.head < cap ∧ f.tail < cap ∧ f.count ≤ cap ∧ (f.head + f.count) % cap = f.tail

/-- Read `len` consecutive logical elements from circular buffer `buf` of size `cap`
    starting at index `start`. -/
def readRing {α : Type} (buf : Nat → α) (cap start : Nat) : Nat → List α
  | 0 => []
  | k + 1 => buf (start % cap) :: readRing buf cap (start + 1) k

/-- Abstract queue contents of a circular FIFO. -/
def RingFifo.toQueue {α : Type} {cap : Nat} (f : RingFifo α cap) : List α :=
  readRing f.buf cap f.head f.count

theorem readRing_length {α : Type} (buf : Nat → α) (cap start k : Nat) :
    (readRing buf cap start k).length = k := by
  induction k generalizing start with
  | zero => rfl
  | succ k ih => simp [readRing, ih]

theorem RingFifo.toQueue_length {α : Type} {cap : Nat} (f : RingFifo α cap) :
    f.toQueue.length = f.count :=
  readRing_length f.buf cap f.head f.count

/-- Updating `buf` at index `idx` does not affect `readRing` if `idx` is disjoint from
    `(start + i) % cap` for all `i < k`. -/
theorem readRing_update_disjoint {α : Type} (buf : Nat → α) (cap start k idx : Nat) (x : α)
    (hdisj : ∀ i, i < k → (start + i) % cap ≠ idx) :
    readRing (fun j => if j = idx then x else buf j) cap start k =
    readRing buf cap start k := by
  induction k generalizing start with
  | zero => rfl
  | succ k ih =>
    simp only [readRing]
    have h0 : start % cap ≠ idx := by
      have := hdisj 0 (Nat.zero_lt_succ k)
      simpa using this
    simp only [h0, ↓reduceIte]
    congr 1
    apply ih (start + 1)
    intro i hi
    have := hdisj (i + 1) (Nat.succ_lt_succ hi)
    simpa [Nat.add_assoc, Nat.add_comm 1 i] using this

/-- Appending one element at the tail of `readRing`. -/
theorem readRing_snoc {α : Type} (buf : Nat → α) (cap start k : Nat) :
    readRing buf cap start (k + 1) =
    readRing buf cap start k ++ [buf ((start + k) % cap)] := by
  induction k generalizing start with
  | zero => simp [readRing]
  | succ k ih =>
    change buf (start % cap) :: readRing buf cap (start + 1) (k + 1) =
           buf (start % cap) :: (readRing buf cap (start + 1) k ++ [buf ((start + (k + 1)) % cap)])
    congr 1
    rw [ih (start + 1)]
    have hidx : start + 1 + k = start + (k + 1) := by omega
    rw [hidx]

/-- Modulo congruence for `readRing`: shifting `start` to `start % cap` preserves contents. -/
theorem readRing_mod_start {α : Type} (buf : Nat → α) (cap start k : Nat) :
    readRing buf cap (start % cap) k = readRing buf cap start k := by
  induction k generalizing start with
  | zero => rfl
  | succ k ih =>
    simp only [readRing, Nat.mod_mod]
    congr 1
    have hmod : (start % cap + 1) % cap = (start + 1) % cap := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    rw [← ih (start % cap + 1), hmod, ih (start + 1)]

/-- Synchronous hardware reset: initializes `head = tail = count = 0` and clears `buf`. -/
def RingFifo.reset {α : Type} (cap : Nat) (defaultVal : α) : RingFifo α cap :=
  { buf := fun _ => defaultVal, head := 0, tail := 0, count := 0 }

/-- Reset initializes `head = 0`, `tail = 0`, and `count = 0`. -/
theorem RingFifo.reset_zero {α : Type} (cap : Nat) (d : α) :
    (RingFifo.reset cap d).head = 0 ∧
    (RingFifo.reset cap d).tail = 0 ∧
    (RingFifo.reset cap d).count = 0 :=
  ⟨rfl, rfl, rfl⟩

/-- Reset establishes the full hardware `WF` invariant for any `cap > 0`. -/
theorem RingFifo.reset_wf {α : Type} (cap : Nat) (d : α) (hcap : 0 < cap) :
    (RingFifo.reset cap d).WF := by
  refine ⟨hcap, hcap, hcap, Nat.zero_le cap, ?_⟩
  simp [RingFifo.reset]

/-- Reset produces the empty abstract queue `[]`. -/
theorem RingFifo.reset_toQueue {α : Type} (cap : Nat) (d : α) :
    (RingFifo.reset cap d).toQueue = [] := rfl

/-- Guarded hardware `push`: writes `x` at `tail`, advances `tail := (tail + 1) % cap`,
    increments `count`, and fails closed (`none`) when full (`count ≥ cap`). -/
def RingFifo.push {α : Type} {cap : Nat} (f : RingFifo α cap) (x : α) :
    Option (RingFifo α cap) :=
  if f.count < cap then
    some {
      buf   := fun j => if j = f.tail then x else f.buf j
      head  := f.head
      tail  := (f.tail + 1) % cap
      count := f.count + 1
    }
  else
    none

/-- Guarded hardware `pop`: reads `buf[head]`, advances `head := (head + 1) % cap`,
    decrements `count`, and fails closed (`none`) when empty (`count = 0`). -/
def RingFifo.pop {α : Type} {cap : Nat} (f : RingFifo α cap) :
    Option (α × RingFifo α cap) :=
  if 0 < f.count then
    some (f.buf f.head, {
      buf   := f.buf
      head  := (f.head + 1) % cap
      tail  := f.tail
      count := f.count - 1
    })
  else
    none

/-- Simultaneous same-cycle hardware `pushPop` (supported whenever `0 < count`, even when full):
    reads `buf[head]`, writes `x` at `tail`, and advances both `head` and `tail` mod `cap`. -/
def RingFifo.pushPop {α : Type} {cap : Nat} (f : RingFifo α cap) (x : α) :
    Option (α × RingFifo α cap) :=
  if 0 < f.count then
    some (f.buf f.head, {
      buf   := fun j => if j = f.tail then x else f.buf j
      head  := (f.head + 1) % cap
      tail  := (f.tail + 1) % cap
      count := f.count
    })
  else
    none

/-- `push` fails closed when the FIFO is full (`count = cap`). -/
theorem RingFifo.push_full_none {α : Type} {cap : Nat} (f : RingFifo α cap) (x : α)
    (hfull : cap ≤ f.count) :
    f.push x = none := by
  have hnot : ¬ (f.count < cap) := by omega
  simp [RingFifo.push, hnot]

/-- `pop` fails closed when the FIFO is empty (`count = 0`). -/
theorem RingFifo.pop_empty_none {α : Type} {cap : Nat} (f : RingFifo α cap)
    (hempty : f.count = 0) :
    f.pop = none := by
  simp [RingFifo.pop, hempty]

private theorem mod_add_one_eq (a cap : Nat) :
    (a % cap + 1) % cap = (a + 1) % cap := by
  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]

/-- `push` preserves the hardware `WF` invariant (including `0 ≤ count ≤ cap`). -/
theorem RingFifo.push_wf {α : Type} {cap : Nat} (f f' : RingFifo α cap) (x : α)
    (hwf : f.WF) (hpush : f.push x = some f') :
    f'.WF := by
  rcases hwf with ⟨hcap, hhead, htail, _, hring⟩
  unfold RingFifo.push at hpush
  split at hpush
  · next hlt =>
    simp only [Option.some.injEq] at hpush
    subst hpush
    refine ⟨hcap, hhead, Nat.mod_lt _ hcap, by dsimp; omega, ?_⟩
    dsimp only
    rw [← Nat.add_assoc, ← mod_add_one_eq (f.head + f.count) cap, hring]
  · simp at hpush

/-- Modular non-aliasing lemma: for `i < k < cap`, `(start + i) % cap ≠ (start + k) % cap`. -/
private theorem mod_add_ne_of_lt {cap start i k : Nat} (hik : i < k) (hkcap : k < cap) :
    (start + i) % cap ≠ (start + k) % cap := by
  intro heq
  have h2 : start + k = start + i + (k - i) := by omega
  have h4 : (start + k) % cap = ((start + k) % cap + (k - i) % cap) % cap :=
    calc (start + k) % cap
      _ = (start + i + (k - i)) % cap := by rw [h2]
      _ = ((start + i) % cap + (k - i) % cap) % cap := Nat.add_mod _ _ _
      _ = ((start + k) % cap + (k - i) % cap) % cap := by rw [heq]
  have hki_lt : k - i < cap := by omega
  have hki_mod : (k - i) % cap = k - i := Nat.mod_eq_of_lt hki_lt
  have hlt_rem : (start + k) % cap < cap := Nat.mod_lt _ (by omega)
  rw [hki_mod] at h4
  by_cases hsum : (start + k) % cap + (k - i) < cap
  · rw [Nat.mod_eq_of_lt hsum] at h4
    omega
  · have hsub : ((start + k) % cap + (k - i)) % cap = (start + k) % cap + (k - i) - cap := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [hsub] at h4
    omega

/-- `push` refines mathematical queue snoc (`q ++ [x]`). -/
theorem RingFifo.push_refines {α : Type} {cap : Nat} (f f' : RingFifo α cap) (x : α)
    (hwf : f.WF) (hpush : f.push x = some f') :
    f'.toQueue = f.toQueue ++ [x] := by
  rcases hwf with ⟨hcap, _, _, _, hring⟩
  unfold RingFifo.push at hpush
  split at hpush
  · next hlt =>
    simp only [Option.some.injEq] at hpush
    subst hpush
    unfold RingFifo.toQueue
    dsimp only
    rw [readRing_snoc]
    simp only [hring, ↓reduceIte]
    congr 1
    apply readRing_update_disjoint
    intro i hi
    rw [← hring]
    exact mod_add_ne_of_lt hi hlt
  · simp at hpush

/-- `pop` preserves the hardware `WF` invariant. -/
theorem RingFifo.pop_wf {α : Type} {cap : Nat} (f f' : RingFifo α cap) (v : α)
    (hwf : f.WF) (hpop : f.pop = some (v, f')) :
    f'.WF := by
  rcases hwf with ⟨hcap, hhead, htail, hle, hring⟩
  unfold RingFifo.pop at hpop
  split at hpop
  · next hpos =>
    simp only [Option.some.injEq, Prod.mk.injEq] at hpop
    rcases hpop with ⟨_, rfl⟩
    refine ⟨hcap, Nat.mod_lt _ hcap, htail, by dsimp; omega, ?_⟩
    dsimp only
    have h1 : ((f.head + 1) % cap + (f.count - 1)) % cap =
              ((f.head + 1) + (f.count - 1)) % cap := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    rw [h1]
    have h2 : f.head + 1 + (f.count - 1) = f.head + f.count := by omega
    rw [h2, hring]
  · simp at hpop

/-- `pop` refines mathematical queue head/tail (`q = v :: q'`). -/
theorem RingFifo.pop_refines {α : Type} {cap : Nat} (f f' : RingFifo α cap) (v : α)
    (hwf : f.WF) (hpop : f.pop = some (v, f')) :
    f.toQueue = v :: f'.toQueue := by
  rcases hwf with ⟨hcap, hhead, _, _, _⟩
  unfold RingFifo.pop at hpop
  split at hpop
  · next hpos =>
    simp only [Option.some.injEq, Prod.mk.injEq] at hpop
    rcases hpop with ⟨rfl, rfl⟩
    unfold RingFifo.toQueue
    dsimp only
    cases hc : f.count with
    | zero => omega
    | succ k =>
      simp only [readRing, Nat.mod_eq_of_lt hhead, Nat.add_sub_cancel]
      congr 1
      exact (readRing_mod_start f.buf cap (f.head + 1) k).symm
  · simp at hpop

/-- `pushPop` preserves the hardware `WF` invariant (even when `count = cap`). -/
theorem RingFifo.pushPop_wf {α : Type} {cap : Nat} (f f' : RingFifo α cap) (x v : α)
    (hwf : f.WF) (hpp : f.pushPop x = some (v, f')) :
    f'.WF := by
  rcases hwf with ⟨hcap, _, _, hle, hring⟩
  unfold RingFifo.pushPop at hpp
  split at hpp
  · next hpos =>
    simp only [Option.some.injEq, Prod.mk.injEq] at hpp
    rcases hpp with ⟨_, rfl⟩
    refine ⟨hcap, Nat.mod_lt _ hcap, Nat.mod_lt _ hcap, hle, ?_⟩
    dsimp only
    have h1 : ((f.head + 1) % cap + f.count) % cap = ((f.head + f.count) % cap + 1) % cap := by
      rw [Nat.add_mod ((f.head + 1) % cap), Nat.mod_mod, ← Nat.add_mod]
      have hcomm : f.head + 1 + f.count = f.head + f.count + 1 := by omega
      rw [hcomm, ← mod_add_one_eq (f.head + f.count) cap]
    rw [h1, hring]
  · simp at hpp

/-- `pushPop` refines simultaneous enqueue-and-dequeue (`q ++ [x] = v :: q'`). -/
theorem RingFifo.pushPop_refines {α : Type} {cap : Nat} (f f' : RingFifo α cap) (x v : α)
    (hwf : f.WF) (hpp : f.pushPop x = some (v, f')) :
    f.toQueue ++ [x] = v :: f'.toQueue := by
  rcases hwf with ⟨hcap, hhead, _, hle, hring⟩
  unfold RingFifo.pushPop at hpp
  split at hpp
  · next hpos =>
    simp only [Option.some.injEq, Prod.mk.injEq] at hpp
    rcases hpp with ⟨rfl, rfl⟩
    unfold RingFifo.toQueue
    dsimp only
    cases hc : f.count with
    | zero => omega
    | succ k =>
      change (f.buf (f.head % cap) :: readRing f.buf cap (f.head + 1) k) ++ [x] =
             f.buf f.head :: readRing (fun j => if j = f.tail then x else f.buf j)
                                      cap ((f.head + 1) % cap) (k + 1)
      rw [List.cons_append, Nat.mod_eq_of_lt hhead]
      congr 1
      rw [readRing_mod_start, readRing_snoc]
      have htail_idx : (f.head + 1 + k) % cap = f.tail := by
        have hsum : f.head + 1 + k = f.head + (k + 1) := by omega
        rw [hsum, ← hc, hring]
      simp only [htail_idx, ↓reduceIte]
      congr 1
      symm
      apply readRing_update_disjoint
      intro i hi
      rw [← htail_idx]
      have hlt_cap : k < cap := by omega
      exact mod_add_ne_of_lt hi hlt_cap
  · simp at hpp

/-- FIFO operations for multi-step trace verification. -/
inductive FifoOp (α : Type) where
  | reset (d : α)
  | push (x : α)
  | pop
  | pushPop (x : α)
  deriving DecidableEq, Repr

/-- Execute a single FIFO operation, leaving state unchanged on guarded rejection (hardware stall). -/
def RingFifo.execOp {α : Type} {cap : Nat} (f : RingFifo α cap) : FifoOp α → RingFifo α cap
  | .reset d   => RingFifo.reset cap d
  | .push x    => (f.push x).getD f
  | .pop       => match f.pop with | some (_, f') => f' | none => f
  | .pushPop x => match f.pushPop x with | some (_, f') => f' | none => f

/-- Execute a sequence of hardware FIFO operations. -/
def RingFifo.execOps {α : Type} {cap : Nat} (f : RingFifo α cap) : List (FifoOp α) → RingFifo α cap
  | [] => f
  | op :: rest => (f.execOp op).execOps rest

/-- Multi-step bounded FIFO safety: any sequence of `reset`/`push`/`pop`/`pushPop` preserves `WF`
    (hence `0 ≤ count ≤ cap`, `head < cap`, `tail < cap`, and `(head + count) % cap = tail`). -/
theorem RingFifo.execOps_wf {α : Type} {cap : Nat} (f : RingFifo α cap) (ops : List (FifoOp α))
    (hwf : f.WF) :
    (f.execOps ops).WF := by
  induction ops generalizing f with
  | nil => exact hwf
  | cons op rest ih =>
    apply ih
    cases op with
    | reset d => exact RingFifo.reset_wf cap d hwf.1
    | push x =>
      simp only [RingFifo.execOp]
      cases hp : f.push x with
      | none => exact hwf
      | some f' => exact RingFifo.push_wf f f' x hwf hp
    | pop =>
      simp only [RingFifo.execOp]
      cases hp : f.pop with
      | none => exact hwf
      | some p => exact RingFifo.pop_wf f p.2 p.1 hwf hp
    | pushPop x =>
      simp only [RingFifo.execOp]
      cases hp : f.pushPop x with
      | none => exact hwf
      | some p => exact RingFifo.pushPop_wf f p.2 x p.1 hwf hp

/-- Single push-then-pop on a reset FIFO returns the pushed value and restores `count = 0`. -/
theorem RingFifo.reset_push_pop {α : Type} (cap : Nat) (d x : α) (hcap : 0 < cap) :
    ∃ f1 f2, (RingFifo.reset cap d).push x = some f1 ∧
             f1.pop = some (x, f2) ∧
             f2.count = 0 ∧
             f2.toQueue = [] := by
  let f1 : RingFifo α cap :=
    { buf := fun j => if j = 0 then x else d, head := 0, tail := 1 % cap, count := 1 }
  let f2 : RingFifo α cap :=
    { buf := fun j => if j = 0 then x else d, head := 1 % cap, tail := 1 % cap, count := 0 }
  refine ⟨f1, f2, ?_, ?_, rfl, rfl⟩
  · simp [RingFifo.reset, RingFifo.push, hcap, f1]; rfl
  · simp [RingFifo.pop, f1, f2]


/-! ============================================================================
    Part 3: Signed Verilog Literal Encoding (`-64'sdN`) & Two's-Complement Exactness
    ============================================================================ -/

/-- Map digit `0..9` to its ASCII character `'0'..'9'`. -/
def digitChar (d : Nat) : Char :=
  Char.ofNat (48 + d)

/-- Parse a single ASCII decimal digit `'0'..'9'`. -/
def parseDigit (c : Char) : Option Nat :=
  let n := c.toNat
  if 48 ≤ n ∧ n ≤ 57 then some (n - 48) else none

private theorem digitChar_toNat (d : Nat) (hd : d < 10) :
    (digitChar d).toNat = 48 + d := by
  unfold digitChar Char.ofNat
  have hvalid : Nat.isValidChar (48 + d) := Or.inl (by omega)
  simp only [hvalid, ↓reduceDIte, Char.toNat, Char.ofNatAux]
  rfl

theorem parseDigit_digitChar (d : Nat) (hd : d < 10) :
    parseDigit (digitChar d) = some d := by
  unfold parseDigit
  rw [digitChar_toNat d hd]
  have h1 : 48 ≤ 48 + d ∧ 48 + d ≤ 57 := by omega
  simp [h1]

/-- Canonical base-10 digit list for `n : Nat` (non-empty, MSB first, zero leading zeros
    except `"0"` for `0`). -/
def fmtNatChars (n : Nat) : List Char :=
  if _h : n < 10 then
    [digitChar n]
  else
    fmtNatChars (n / 10) ++ [digitChar (n % 10)]
termination_by n
decreasing_by
  exact Nat.div_lt_self (by omega) (by decide)

/-- Canonical base-10 ASCII string for `n : Nat`. -/
def fmtNat (n : Nat) : String :=
  String.ofList (fmtNatChars n)

/-- Left-to-right base-10 decimal accumulator parser. -/
def parseDecAux (acc : Nat) : List Char → Option Nat
  | [] => some acc
  | c :: rest =>
    match parseDigit c with
    | none => none
    | some d => parseDecAux (acc * 10 + d) rest

/-- Non-empty base-10 decimal parser (rejects empty strings and any non-digit character
    such as `'-'`). -/
def parseDecChars : List Char → Option Nat
  | [] => none
  | c :: rest =>
    match parseDigit c with
    | none => none
    | some d => parseDecAux d rest

theorem parseDecAux_append (acc : Nat) (xs ys : List Char) (m : Nat)
    (hxs : parseDecAux acc xs = some m) :
    parseDecAux acc (xs ++ ys) = parseDecAux m ys := by
  induction xs generalizing acc with
  | nil =>
    simp only [parseDecAux, Option.some.injEq] at hxs
    subst hxs
    rfl
  | cons c rest ih =>
    simp only [List.cons_append, parseDecAux] at hxs ⊢
    cases hd : parseDigit c with
    | none =>
      rw [hd] at hxs
      simp at hxs
    | some d =>
      rw [hd] at hxs
      exact ih (acc * 10 + d) hxs

theorem fmtNatChars_nonempty (n : Nat) : fmtNatChars n ≠ [] := by
  unfold fmtNatChars
  split
  · simp
  · simp

theorem parseDecAux_fmtNatChars (n : Nat) :
    parseDecAux 0 (fmtNatChars n) = some n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    unfold fmtNatChars
    split
    · next hlt =>
      simp only [parseDecAux, parseDigit_digitChar n hlt, Nat.zero_mul, Nat.zero_add]
    · next hge =>
      have hdiv_lt : n / 10 < n := Nat.div_lt_self (by omega) (by decide)
      have hrec := ih (n / 10) hdiv_lt
      rw [parseDecAux_append 0 (fmtNatChars (n / 10)) [digitChar (n % 10)] (n / 10) hrec]
      have hmod_lt : n % 10 < 10 := Nat.mod_lt n (by decide)
      simp only [parseDecAux, parseDigit_digitChar (n % 10) hmod_lt]
      have hdivmod : n / 10 * 10 + n % 10 = n := by omega
      rw [hdivmod]

theorem parseDecChars_fmtNatChars (n : Nat) :
    parseDecChars (fmtNatChars n) = some n := by
  have hne := fmtNatChars_nonempty n
  have haux := parseDecAux_fmtNatChars n
  cases h : fmtNatChars n with
  | nil => exact absurd h hne
  | cons c rest =>
    rw [h] at haux
    simp only [parseDecAux, Nat.zero_mul, Nat.zero_add] at haux
    simp only [parseDecChars]
    exact haux

/-- Structured IEEE 1800-2017 signed decimal Verilog literal:
    `neg = false` -> `width'sd<mag>`, `neg = true` -> `-width'sd<mag>`. -/
structure SignedVerilogLit where
  neg   : Bool
  width : Nat
  mag   : Nat
  deriving DecidableEq, Repr

/-- Encode any integer `v : Int` into a width-`w` signed Verilog literal AST. -/
def encodeSignedVerilogLit (w : Nat) (v : Int) : SignedVerilogLit :=
  { neg := decide (v < 0), width := w, mag := v.natAbs }

/-- IEEE 1800-2017 §5.7.1 two's-complement bit-vector evaluation of a signed decimal literal:
    `W'sdN` evaluates to `BitVec.ofNat W N`, and `-W'sdN` evaluates to `-(BitVec.ofNat W N)`. -/
def evalSignedVerilogLit (lit : SignedVerilogLit) : BitVec lit.width :=
  let u := BitVec.ofNat lit.width lit.mag
  if lit.neg then -u else u

/-- Signed 64-bit Verilog literal formatter matching fixed `hdl_const_line`:
    - `v < 0` -> `"-64'sd" ++ fmtNat v.natAbs`
    - `v ≥ 0` -> `"64'sd" ++ fmtNat v.natAbs`
    Never emits the invalid syntax `"64'sd-N"`. -/
def fmtSignedVerilog64 (v : Int) : String :=
  if v < 0 then
    "-64'sd" ++ fmtNat v.natAbs
  else
    "64'sd" ++ fmtNat v.natAbs

/-- IEEE 1800-2017 strict parser for 64-bit signed decimal Verilog literals
    (`"64'sd<digits>"` or `"-64'sd<digits>"`). Rejects malformed `"64'sd-N"`. -/
def parseSignedVerilog64Chars : List Char → Option SignedVerilogLit
  | '-' :: '6' :: '4' :: '\'' :: 's' :: 'd' :: digits =>
    match parseDecChars digits with
    | some mag => some { neg := true, width := 64, mag := mag }
    | none => none
  | '6' :: '4' :: '\'' :: 's' :: 'd' :: digits =>
    match parseDecChars digits with
    | some mag => some { neg := false, width := 64, mag := mag }
    | none => none
  | _ => none

/-- Parse and evaluate a 64-bit signed Verilog literal string to its exact `BitVec 64`. -/
def evalSignedVerilog64 (s : String) : Option (BitVec 64) :=
  match parseSignedVerilog64Chars s.toList with
  | none => none
  | some lit =>
    if h : lit.width = 64 then
      some (h ▸ evalSignedVerilogLit lit)
    else
      none

/-- Core algebraic identity: for ANY width `w` and ANY integer `v : Int`,
    evaluating `encodeSignedVerilogLit w v` produces the exact two's-complement `BitVec.ofInt w v`. -/
theorem evalSignedVerilogLit_eq_ofInt (w : Nat) (v : Int) :
    evalSignedVerilogLit (encodeSignedVerilogLit w v) = BitVec.ofInt w v := by
  unfold evalSignedVerilogLit encodeSignedVerilogLit
  by_cases hneg : v < 0
  · simp only [hneg, decide_true, ↓reduceIte]
    have hv : v = -(v.natAbs : Int) := by omega
    rw [hv, BitVec.ofInt_neg, BitVec.ofInt_natCast, Int.natAbs_neg, Int.natAbs_natCast]
  · simp only [hneg, decide_false, Bool.false_eq_true, ↓reduceIte]
    have hv : v = (v.natAbs : Int) := by omega
    rw [hv, BitVec.ofInt_natCast, Int.natAbs_natCast]

private theorem two_pow_pos (k : Nat) : 0 < 2 ^ k := by
  induction k with
  | zero => decide
  | succ m ihm =>
    rw [Nat.pow_succ]
    omega

/-- Arbitrary-width exact signed value preservation: for any `w > 0` and any `v` in the
    signed `w`-bit two's-complement range `[-2^(w-1), 2^(w-1) - 1]`,
    `(evalSignedVerilogLit (encodeSignedVerilogLit w v)).toInt = v`. -/
theorem evalSignedVerilogLit_toInt_exact (w : Nat) (hw : 0 < w) (v : Int)
    (hlo : -(2 ^ (w - 1) : Int) ≤ v) (hhi : v < (2 ^ (w - 1) : Int)) :
    (evalSignedVerilogLit (encodeSignedVerilogLit w v)).toInt = v := by
  rw [evalSignedVerilogLit_eq_ofInt]
  change (BitVec.ofInt w v).toInt = v
  rw [BitVec.toInt_ofInt]
  have hnat : 2 ^ w = 2 * 2 ^ (w - 1) := by
    cases w with
    | zero => omega
    | succ m =>
      simp only [Nat.add_sub_cancel, Nat.pow_succ]
      omega
  have hcast_w : ((2 ^ w : Nat) : Int) = 2 * (2 ^ (w - 1) : Int) := by
    rw [hnat, Int.natCast_mul, Int.natCast_pow]; rfl
  have hpos_half : 0 < 2 ^ (w - 1) := two_pow_pos (w - 1)
  have hcast_pos : (0 : Int) < (2 ^ (w - 1) : Int) := by
    have : ((0 : Nat) : Int) < ((2 ^ (w - 1) : Nat) : Int) := Int.ofNat_lt.mpr hpos_half
    simpa [Int.natCast_pow] using this
  have hhalf_int : (((2 ^ w : Nat) : Int) + 1) / 2 = (2 ^ (w - 1) : Int) := by omega
  unfold Int.bmod
  rw [hhalf_int]
  by_cases hge0 : 0 ≤ v
  · have hmod : v % ((2 ^ w : Nat) : Int) = v := Int.emod_eq_of_lt hge0 (by omega)
    rw [hmod]
    simp [hhi]
  · have hmod : v % ((2 ^ w : Nat) : Int) = v + ((2 ^ w : Nat) : Int) := by
      have h1 : (v + ((2 ^ w : Nat) : Int)) % ((2 ^ w : Nat) : Int) = v % ((2 ^ w : Nat) : Int) :=
        Int.add_emod_right v ((2 ^ w : Nat) : Int)
      rw [← h1]
      exact Int.emod_eq_of_lt (by omega) (by omega)
    rw [hmod]
    have hnotlt : ¬ (v + ((2 ^ w : Nat) : Int) < (2 ^ (w - 1) : Int)) := by omega
    simp only [hnotlt, ↓reduceIte]
    omega

/-- String-level parsing soundness: `fmtSignedVerilog64 v` ALWAYS parses back to
    `encodeSignedVerilogLit 64 v`. -/
theorem parseSignedVerilog64_fmt (v : Int) :
    parseSignedVerilog64Chars (fmtSignedVerilog64 v).toList =
    some (encodeSignedVerilogLit 64 v) := by
  unfold fmtSignedVerilog64 fmtNat encodeSignedVerilogLit
  by_cases hneg : v < 0
  · simp only [hneg, ↓reduceIte, decide_true]
    have hlist : ("-64'sd" ++ String.ofList (fmtNatChars v.natAbs)).toList =
        '-' :: '6' :: '4' :: '\'' :: 's' :: 'd' :: fmtNatChars v.natAbs := by
      simp [String.toList_append, String.toList_ofList]
    rw [hlist]
    simp only [parseSignedVerilog64Chars, parseDecChars_fmtNatChars]
  · simp only [hneg, ↓reduceIte, decide_false]
    have hlist : ("64'sd" ++ String.ofList (fmtNatChars v.natAbs)).toList =
        '6' :: '4' :: '\'' :: 's' :: 'd' :: fmtNatChars v.natAbs := by
      simp [String.toList_append, String.toList_ofList]
    rw [hlist]
    simp only [parseSignedVerilog64Chars, parseDecChars_fmtNatChars]

/-- Main 64-bit signed Verilog literal soundness theorem:
    For EVERY `v : Int`, formatting `v` with `fmtSignedVerilog64` and parsing/evaluating it
    under IEEE 1800-2017 §5.7.1 semantics yields `some (BitVec.ofInt 64 v)`. -/
theorem evalSignedVerilog64_fmt_exact_bv (v : Int) :
    evalSignedVerilog64 (fmtSignedVerilog64 v) = some (BitVec.ofInt 64 v) := by
  unfold evalSignedVerilog64
  rw [parseSignedVerilog64_fmt v]
  simp only [encodeSignedVerilogLit, ↓reduceDIte]
  congr 1
  exact evalSignedVerilogLit_eq_ofInt 64 v

/-- Exact signed 64-bit integer preservation theorem (including `INT64_MIN = -2^63`
    and `INT64_MAX = 2^63 - 1`):
    for all `-2^63 ≤ v < 2^63`, `(evalSignedVerilog64 (fmtSignedVerilog64 v)).map BitVec.toInt = some v`. -/
theorem evalSignedVerilog64_fmt_exact_int (v : Int)
    (hlo : -(2 ^ 63 : Int) ≤ v) (hhi : v < (2 ^ 63 : Int)) :
    (evalSignedVerilog64 (fmtSignedVerilog64 v)).map BitVec.toInt = some v := by
  rw [evalSignedVerilog64_fmt_exact_bv v]
  simp only [Option.map_some, Option.some.injEq]
  have h := evalSignedVerilogLit_toInt_exact 64 (by decide) v hlo hhi
  rw [evalSignedVerilogLit_eq_ofInt] at h
  exact h

/-- Complete `BitVec 64` round-trip theorem: EVERY 64-bit two's-complement machine word
    survives signed Verilog literal formatting and IEEE 1800-2017 parsing bit-identically. -/
theorem evalSignedVerilog64_fmt_bitvec64_roundtrip (x : BitVec 64) :
    evalSignedVerilog64 (fmtSignedVerilog64 x.toInt) = some x := by
  rw [evalSignedVerilog64_fmt_exact_bv x.toInt, BitVec.ofInt_toInt]

/-- Syntax hygiene theorem: the digit suffix of `fmtSignedVerilog64 v` contains ONLY
    ASCII decimal digits `'0'..'9'` (never a stray `'-'` after `'sd`). -/
theorem fmtSignedVerilog64_digits_only (v : Int) :
    ∀ c ∈ fmtNatChars v.natAbs, '0' ≤ c ∧ c ≤ '9' := by
  intro c hc
  have hgen : ∀ n, ∀ ch ∈ fmtNatChars n, '0' ≤ ch ∧ ch ≤ '9' := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro ch hch
      unfold fmtNatChars at hch
      split at hch
      · next hlt =>
        simp only [List.mem_singleton] at hch
        subst hch
        have hval := digitChar_toNat n hlt
        constructor
        · change (48 : Nat) ≤ (digitChar n).toNat; omega
        · change (digitChar n).toNat ≤ (57 : Nat); omega
      · next hge =>
        simp only [List.mem_append, List.mem_singleton] at hch
        rcases hch with hleft | rfl
        · exact ih (n / 10) (Nat.div_lt_self (by omega) (by decide)) ch hleft
        · have hmod : n % 10 < 10 := Nat.mod_lt n (by decide)
          have hval := digitChar_toNat (n % 10) hmod
          constructor
          · change (48 : Nat) ≤ (digitChar (n % 10)).toNat; omega
          · change (digitChar (n % 10)).toNat ≤ (57 : Nat); omega
  exact hgen v.natAbs c hc


/-! ============================================================================
    Part 4: Fail-Closed Negative Controls & Executable Witnesses
    ============================================================================ -/

/-- Negative Control 1: Without the SDF balance equation `prod * r_src = cons * r_dst`,
    repeating a periodic schedule does NOT conserve tokens. -/
theorem neg_unbalanced_sdf_breaks_conservation :
    ¬ (∀ ch : SdfChannel, ∀ tr : List SdfEvent, ∀ cEnd : Nat,
        countSrc tr = ch.rSrc →
        countDst tr = ch.rDst →
        runSdf ch ch.initTokens tr = some cEnd →
        cEnd = ch.initTokens) := by
  intro h
  let ch : SdfChannel := { prod := 2, cons := 1, initTokens := 0, rSrc := 1, rDst := 1 }
  let tr : List SdfEvent := [.fireSrc, .fireDst]
  have h1 := h ch tr 1 (by decide) (by decide) (by decide)
  exact absurd h1 (by decide)

/-- Negative Control 2: Unbalanced SDF channel grows unboundedly across `n` periods
    (`prod = 2, cons = 1, rSrc = 1, rDst = 1` reaches occupancy `n` after `n` periods,
    exceeding `cap` at `n = cap + 1`). -/
theorem neg_unbalanced_sdf_exceeds_any_cap (cap : Nat) :
    ∃ ch : SdfChannel, ∃ tr : List SdfEvent, ∃ cEnd : Nat,
      countSrc tr = ch.rSrc ∧
      countDst tr = ch.rDst ∧
      runSdf ch ch.initTokens (repeatTrace (cap + 1) tr) = some cEnd ∧
      cap < cEnd := by
  let ch : SdfChannel := { prod := 2, cons := 1, initTokens := 0, rSrc := 1, rDst := 1 }
  let tr : List SdfEvent := [.fireSrc, .fireDst]
  have hstep : ∀ k c : Nat, runSdf ch c (repeatTrace k tr) = some (c + k) := by
    intro k
    induction k with
    | zero =>
      intro c
      simp [repeatTrace, runSdf]
    | succ m ihm =>
      intro c
      simp only [repeatTrace, runSdf_append]
      have h1 : runSdf ch c tr = some (c + 1) := by
        simp only [tr, runSdf, stepSdf, ch]
        have hle : 1 ≤ c + 2 := by omega
        simp [hle]
      rw [h1]
      dsimp only
      rw [ihm (c + 1)]
      congr 1
      omega
  refine ⟨ch, tr, cap + 1, by decide, by decide, ?_, by omega⟩
  simpa [ch] using hstep (cap + 1) 0

/-- Negative Control 3: Pushing into a full `RingFifo` without checking `count < cap`
    violates `count ≤ cap` and corrupts the FIFO invariant. -/
theorem neg_fifo_unguarded_push_overflows :
    ¬ (∀ (f : RingFifo Nat 2) (x : Nat),
        f.WF →
        ({ buf := fun j => if j = f.tail then x else f.buf j
           head := f.head
           tail := (f.tail + 1) % 2
           count := f.count + 1 : RingFifo Nat 2 }).WF) := by
  intro h
  let f : RingFifo Nat 2 := { buf := fun _ => 0, head := 0, tail := 0, count := 2 }
  have hwf : f.WF := by
    refine ⟨by decide, by decide, by decide, by decide, by decide⟩
  have hbad := h f 99 hwf
  have hle : 3 ≤ 2 := hbad.2.2.2.1
  omega

/-- Negative Control 4: Popping an empty `RingFifo` without checking `0 < count`
    breaks the circular pointer invariant `(head + count) % cap = tail`. -/
theorem neg_fifo_unguarded_pop_underflows :
    ¬ (∀ (f : RingFifo Nat 4),
        f.WF →
        ({ buf := f.buf
           head := (f.head + 1) % 4
           tail := f.tail
           count := f.count - 1 : RingFifo Nat 4 }).WF) := by
  intro h
  let f : RingFifo Nat 4 := RingFifo.reset 4 0
  have hwf : f.WF := RingFifo.reset_wf 4 0 (by decide)
  have hbad := h f hwf
  have hring : ((0 + 1) % 4 + (0 - 1)) % 4 = 0 := hbad.2.2.2.2
  exact absurd hring (by decide)

/-- Negative Control 5: The buggy literal format `"64'sd-5"` (placing unary minus after `'sd`)
    is REJECTED by IEEE 1800-2017 signed Verilog literal syntax, whereas `fmtSignedVerilog64 (-5)`
    emits `"-64'sd5"` and evaluates to `BitVec.ofInt 64 (-5)`. -/
theorem neg_buggy_verilog_literal_rejected :
    evalSignedVerilog64 "64'sd-5" = none ∧
    fmtSignedVerilog64 (-5) = "-64'sd5" ∧
    evalSignedVerilog64 "-64'sd5" = some (BitVec.ofInt 64 (-5)) := by
  refine ⟨by decide, ?_, by decide⟩
  simp [fmtSignedVerilog64, fmtNat, fmtNatChars, digitChar]

/-- Negative Control 6: Out-of-range integer `2^63` overflows signed 64-bit two's complement
    and does NOT round-trip through `BitVec.toInt`. -/
theorem neg_out_of_range_i64_wraps :
    (BitVec.ofInt 64 (2 ^ 63 : Int)).toInt ≠ (2 ^ 63 : Int) := by
  decide

/-! ### Executable Kernel-Checked Witnesses -/

/-- Multi-rate balanced SDF witness: `prod = 3, cons = 2, rSrc = 2, rDst = 3`,
    `initTokens = 1`, `staticCap = 7`. -/
theorem witness_multirate_sdf_balanced :
    let ch : SdfChannel := { prod := 3, cons := 2, initTokens := 1, rSrc := 2, rDst := 3 }
    let tr : List SdfEvent := [.fireSrc, .fireDst, .fireDst, .fireSrc, .fireDst]
    ch.prod * ch.rSrc = ch.cons * ch.rDst ∧
    countSrc tr = ch.rSrc ∧
    countDst tr = ch.rDst ∧
    runSdf ch ch.initTokens tr = some ch.initTokens ∧
    ch.staticCap = 7 := by
  decide

/-- Circular FIFO wrap-around witness across `reset`, `push`, `pop`, and full-state `pushPop`. -/
theorem witness_ring_fifo_wraparound :
    let f0 : RingFifo Nat 2 := RingFifo.reset 2 0
    match f0.push 10 with
    | none => False
    | some f1 =>
      match f1.push 20 with
      | none => False
      | some f2 =>
        (f2.push 30).isNone = true ∧
        match f2.pushPop 30 with
        | none => False
        | some (v1, f3) =>
          v1 = 10 ∧ f3.toQueue = [20, 30] ∧
          match f3.pop with
          | none => False
          | some (v2, f4) =>
            v2 = 20 ∧ f4.toQueue = [30] := by
  simp [RingFifo.reset, RingFifo.push, RingFifo.pushPop, RingFifo.pop, RingFifo.toQueue, readRing]

/-- Signed Verilog 64-bit literal witnesses including `0`, `42`, `-1`, `INT64_MAX`, `INT64_MIN`. -/
theorem witness_verilog_literals_boundaries :
    fmtSignedVerilog64 0 = "64'sd0" ∧
    fmtSignedVerilog64 42 = "64'sd42" ∧
    fmtSignedVerilog64 (-1) = "-64'sd1" ∧
    (evalSignedVerilog64 "-64'sd9223372036854775808").map BitVec.toInt = some (-9223372036854775808) ∧
    (evalSignedVerilog64 "64'sd9223372036854775807").map BitVec.toInt = some 9223372036854775807 ∧
    (evalSignedVerilog64 (fmtSignedVerilog64 (-9223372036854775808))).map BitVec.toInt =
      some (-9223372036854775808) ∧
    (evalSignedVerilog64 (fmtSignedVerilog64 9223372036854775807)).map BitVec.toInt =
      some 9223372036854775807 := by
  refine ⟨?_, ?_, ?_, by decide, by decide, ?_, ?_⟩
  · simp [fmtSignedVerilog64, fmtNat, fmtNatChars, digitChar]
  · simp [fmtSignedVerilog64, fmtNat, fmtNatChars, digitChar]
  · simp [fmtSignedVerilog64, fmtNat, fmtNatChars, digitChar]
  · exact evalSignedVerilog64_fmt_exact_int (-9223372036854775808) (by decide) (by decide)
  · exact evalSignedVerilog64_fmt_exact_int 9223372036854775807 (by decide) (by decide)

end ZedVerify.HdlSdfFifoLiteralSound

/-! ============================================================================
    Zero-Trust Axiom Guards (`#guard_msgs in #print axioms`)
    ============================================================================ -/

/-- info: 'ZedVerify.HdlSdfFifoLiteralSound.sdf_trace_token_conservation' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.HdlSdfFifoLiteralSound.sdf_trace_token_conservation

/-- info: 'ZedVerify.HdlSdfFifoLiteralSound.sdf_periodic_token_conservation' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.HdlSdfFifoLiteralSound.sdf_periodic_token_conservation

/-- info: 'ZedVerify.HdlSdfFifoLiteralSound.sdf_multi_period_conservation' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.HdlSdfFifoLiteralSound.sdf_multi_period_conservation

/-- info: 'ZedVerify.HdlSdfFifoLiteralSound.sdf_balanced_periodic_fifo_bounded' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.HdlSdfFifoLiteralSound.sdf_balanced_periodic_fifo_bounded

/-- info: 'ZedVerify.HdlSdfFifoLiteralSound.guarded_fifo_step_preserves_bounds' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.HdlSdfFifoLiteralSound.guarded_fifo_step_preserves_bounds

/-- info: 'ZedVerify.HdlSdfFifoLiteralSound.RingFifo.reset_zero' does not depend on any axioms -/
#guard_msgs in
#print axioms ZedVerify.HdlSdfFifoLiteralSound.RingFifo.reset_zero

/-- info: 'ZedVerify.HdlSdfFifoLiteralSound.RingFifo.reset_wf' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ZedVerify.HdlSdfFifoLiteralSound.RingFifo.reset_wf

/-- info: 'ZedVerify.HdlSdfFifoLiteralSound.RingFifo.push_wf' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.HdlSdfFifoLiteralSound.RingFifo.push_wf

/-- info: 'ZedVerify.HdlSdfFifoLiteralSound.RingFifo.push_refines' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.HdlSdfFifoLiteralSound.RingFifo.push_refines

/-- info: 'ZedVerify.HdlSdfFifoLiteralSound.RingFifo.pop_wf' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.HdlSdfFifoLiteralSound.RingFifo.pop_wf

/-- info: 'ZedVerify.HdlSdfFifoLiteralSound.RingFifo.pop_refines' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.HdlSdfFifoLiteralSound.RingFifo.pop_refines

/-- info: 'ZedVerify.HdlSdfFifoLiteralSound.RingFifo.pushPop_wf' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.HdlSdfFifoLiteralSound.RingFifo.pushPop_wf

/-- info: 'ZedVerify.HdlSdfFifoLiteralSound.RingFifo.pushPop_refines' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.HdlSdfFifoLiteralSound.RingFifo.pushPop_refines

/-- info: 'ZedVerify.HdlSdfFifoLiteralSound.RingFifo.execOps_wf' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.HdlSdfFifoLiteralSound.RingFifo.execOps_wf

/-- info: 'ZedVerify.HdlSdfFifoLiteralSound.evalSignedVerilogLit_toInt_exact' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.HdlSdfFifoLiteralSound.evalSignedVerilogLit_toInt_exact

/-- info: 'ZedVerify.HdlSdfFifoLiteralSound.evalSignedVerilog64_fmt_exact_bv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.HdlSdfFifoLiteralSound.evalSignedVerilog64_fmt_exact_bv

/-- info: 'ZedVerify.HdlSdfFifoLiteralSound.evalSignedVerilog64_fmt_exact_int' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.HdlSdfFifoLiteralSound.evalSignedVerilog64_fmt_exact_int

/-- info: 'ZedVerify.HdlSdfFifoLiteralSound.evalSignedVerilog64_fmt_bitvec64_roundtrip' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.HdlSdfFifoLiteralSound.evalSignedVerilog64_fmt_bitvec64_roundtrip

/-- info: 'ZedVerify.HdlSdfFifoLiteralSound.neg_unbalanced_sdf_breaks_conservation' does not depend on any axioms -/
#guard_msgs in
#print axioms ZedVerify.HdlSdfFifoLiteralSound.neg_unbalanced_sdf_breaks_conservation

/-- info: 'ZedVerify.HdlSdfFifoLiteralSound.neg_unbalanced_sdf_exceeds_any_cap' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.HdlSdfFifoLiteralSound.neg_unbalanced_sdf_exceeds_any_cap

/-- info: 'ZedVerify.HdlSdfFifoLiteralSound.neg_fifo_unguarded_push_overflows' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.HdlSdfFifoLiteralSound.neg_fifo_unguarded_push_overflows

/-- info: 'ZedVerify.HdlSdfFifoLiteralSound.neg_fifo_unguarded_pop_underflows' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ZedVerify.HdlSdfFifoLiteralSound.neg_fifo_unguarded_pop_underflows

/-- info: 'ZedVerify.HdlSdfFifoLiteralSound.neg_buggy_verilog_literal_rejected' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.HdlSdfFifoLiteralSound.neg_buggy_verilog_literal_rejected

/-- info: 'ZedVerify.HdlSdfFifoLiteralSound.neg_out_of_range_i64_wraps' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ZedVerify.HdlSdfFifoLiteralSound.neg_out_of_range_i64_wraps
