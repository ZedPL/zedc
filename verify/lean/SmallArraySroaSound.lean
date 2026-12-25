/-
  Wave 5D-30 — Non-Escaping Small `ArrayMake` Scalar-Replacement (SROA) Soundness
  Zero-trust Lean 4 (`--trust=0`) formal soundness proofs mechanizing
  `zed/selfhost/stage1_driver/ir_opt_sroa_stack_agg.zed` and `zed/selfhost/stage1_driver/ir_opt_v5_sroa_unroll_ext.zed` (historical `v0.9.0` pass; see `BOOTSTRAP.md`):
  - `ArrayMake` (`len ≤ 4`) scalar replacement into 4 register lanes (`lane0..lane3`)
  - `ArrayLen`, constant & dynamic `ArrayGet`, unique-owner `ArraySet` vs `#outOfBounds`
  - `ElseHandle` failure propagation, counted `0..k` `Theta` unrolling, `ArrayConcat` push unrolling
  - Escape-fence, `@cryptosafe`, uniqueness (`rc = 1`), length cap (`len ≤ 4`), and repr gating
  - Full trace observational equivalence + 6 negative controls
-/

namespace ZedVerify.SmallArraySroaSound

/-- Failure tag for array bounds checks (`#outOfBounds`). -/
inductive FailTag where | outOfBounds deriving DecidableEq, Repr

/-- Evaluation outcome: either a value `ok v` or a structured failure `fail tag`. -/
inductive Outcome (α : Type) where | ok (v : α) | fail (tag : FailTag) deriving DecidableEq, Repr

def Outcome.isOk {α : Type} : Outcome α → Bool | .ok _ => true | .fail _ => false

/-- `ElseHandle` semantics: forwards `ok v`, recovers from `#outOfBounds` with `fallback`. -/
def elseHandle {α : Type} (body : Outcome α) (fallback : α) : α :=
  match body with | .ok v => v | .fail .outOfBounds => fallback

/-- Reference heap-allocated array with Perceus reference count (`rc = 1` iff unique owner). -/
structure HeapArray where
  elems : List Int
  rc    : Nat
  deriving DecidableEq, Repr

def heapArrayMake (xs : List Int) : HeapArray := { elems := xs, rc := 1 }
def heapArrayLen (h : HeapArray) : Nat := h.elems.length

def heapArrayGet (h : HeapArray) (idx : Int) : Outcome Int :=
  if idx < 0 then .fail .outOfBounds
  else match h.elems[idx.toNat]? with | some v => .ok v | none => .fail .outOfBounds

def heapArraySet (h : HeapArray) (idx : Int) (v : Int) : Outcome HeapArray :=
  if idx < 0 then .fail .outOfBounds
  else if idx.toNat < h.elems.length then .ok { elems := h.elems.set idx.toNat v, rc := 1 }
  else .fail .outOfBounds

def heapArrayConcat (acc rhs : List Int) : List Int := acc ++ rhs
def heapArrayPush (acc : List Int) (v : Int) : List Int := acc ++ [v]

/-- Counted `0..k` `Theta` loop over a heap array reading `ElseHandle { ArrayGet(h, j) }`. -/
def heapCountedTheta (f : Int → Int → Int) (init fb : Int) (h : HeapArray) : Int :=
  let rec loop : Nat → Nat → Int → Int
    | 0, _, acc => acc
    | rem + 1, j, acc => loop rem (j + 1) (f acc (elseHandle (heapArrayGet h (j : Int)) fb))
  loop h.elems.length 0 init

/-- SROA scalar register file for small arrays (`len ≤ 4`), tracking heap allocations. -/
structure SroaLanes where
  len    : Nat
  lane0  : Int
  lane1  : Int
  lane2  : Int
  lane3  : Int
  allocs : Nat := 0
  deriving DecidableEq, Repr

def packLanes (xs : List Int) : SroaLanes :=
  { len := xs.length, lane0 := xs.getD 0 0, lane1 := xs.getD 1 0
    lane2 := xs.getD 2 0, lane3 := xs.getD 3 0, allocs := 0 }

def unpackLanes (r : SroaLanes) : List Int :=
  match r.len with
  | 0 => [] | 1 => [r.lane0] | 2 => [r.lane0, r.lane1]
  | 3 => [r.lane0, r.lane1, r.lane2] | _ => [r.lane0, r.lane1, r.lane2, r.lane3]

def sroaLen (r : SroaLanes) : Nat := r.len

def sroaGetConst (r : SroaLanes) (c : Nat) : Outcome Int :=
  if c < r.len then
    match c with
    | 0 => .ok r.lane0 | 1 => .ok r.lane1 | 2 => .ok r.lane2 | 3 => .ok r.lane3
    | _ => .fail .outOfBounds
  else .fail .outOfBounds

def sroaGetDyn (r : SroaLanes) (idx : Int) : Outcome Int :=
  if idx < 0 then .fail .outOfBounds else sroaGetConst r idx.toNat

def sroaSet (r : SroaLanes) (idx : Int) (v : Int) : Outcome SroaLanes :=
  if idx < 0 then .fail .outOfBounds
  else if idx.toNat < r.len then
    match idx.toNat with
    | 0 => .ok { r with lane0 := v } | 1 => .ok { r with lane1 := v }
    | 2 => .ok { r with lane2 := v } | 3 => .ok { r with lane3 := v }
    | _ => .fail .outOfBounds
  else .fail .outOfBounds

def sroaUnrollTheta (f : Int → Int → Int) (init : Int) (r : SroaLanes) : Int :=
  match r.len with
  | 0 => init | 1 => f init r.lane0 | 2 => f (f init r.lane0) r.lane1
  | 3 => f (f (f init r.lane0) r.lane1) r.lane2
  | _ => f (f (f (f init r.lane0) r.lane1) r.lane2) r.lane3

def sroaConcatPush (acc : List Int) (r : SroaLanes) : List Int :=
  match r.len with
  | 0 => acc | 1 => heapArrayPush acc r.lane0
  | 2 => heapArrayPush (heapArrayPush acc r.lane0) r.lane1
  | 3 => heapArrayPush (heapArrayPush (heapArrayPush acc r.lane0) r.lane1) r.lane2
  | _ => heapArrayPush (heapArrayPush (heapArrayPush (heapArrayPush acc r.lane0) r.lane1) r.lane2) r.lane3

/-- Escape-fence and safety-gate preconditions mirroring `zed/selfhost/stage1_driver/ir_opt_sroa_stack_agg.zed`. -/
structure SroaFence where
  len        : Nat
  escapes    : Bool
  inCrypto   : Bool
  uniqueOwn  : Bool
  reprCompat : Bool
  deriving DecidableEq, Repr

def sroaAllowed (g : SroaFence) : Bool :=
  decide (g.len ≤ 4) && !g.escapes && !g.inCrypto && g.uniqueOwn && g.reprCompat

/-- Operations and observable events for straight-line non-escaping array regions. -/
inductive ArrayOp where
  | len | getConst (c : Nat) | getDyn (idx : Int)
  | set (idx : Int) (v : Int) | elseGet (idx : Int) (fb : Int)
  | elseSetLen (idx : Int) (v : Int) (fbLen : Nat)
  deriving DecidableEq, Repr

inductive ObsEvent where
  | lenOut (n : Nat) | getOut (o : Outcome Int) | setOut (ok : Bool) | valOut (v : Int)
  deriving DecidableEq, Repr

def execHeapOp (h : HeapArray) : ArrayOp → HeapArray × ObsEvent
  | .len => (h, .lenOut (heapArrayLen h))
  | .getConst c => (h, .getOut (heapArrayGet h (c : Int)))
  | .getDyn idx => (h, .getOut (heapArrayGet h idx))
  | .set idx v =>
    match heapArraySet h idx v with
    | .ok h' => (h', .setOut true) | .fail .outOfBounds => (h, .setOut false)
  | .elseGet idx fb => (h, .valOut (elseHandle (heapArrayGet h idx) fb))
  | .elseSetLen idx v fbLen =>
    match heapArraySet h idx v with
    | .ok h' => (h', .lenOut (heapArrayLen h')) | .fail .outOfBounds => (h, .lenOut fbLen)

def execSroaOp (r : SroaLanes) : ArrayOp → SroaLanes × ObsEvent
  | .len => (r, .lenOut (sroaLen r))
  | .getConst c => (r, .getOut (sroaGetConst r c))
  | .getDyn idx => (r, .getOut (sroaGetDyn r idx))
  | .set idx v =>
    match sroaSet r idx v with
    | .ok r' => (r', .setOut true) | .fail .outOfBounds => (r, .setOut false)
  | .elseGet idx fb => (r, .valOut (elseHandle (sroaGetDyn r idx) fb))
  | .elseSetLen idx v fbLen =>
    match sroaSet r idx v with
    | .ok r' => (r', .lenOut (sroaLen r')) | .fail .outOfBounds => (r, .lenOut fbLen)

def runHeapTrace : HeapArray → List ArrayOp → HeapArray × List ObsEvent
  | h, [] => (h, [])
  | h, op :: ops => let (h1, ev) := execHeapOp h op; let (h2, evs) := runHeapTrace h1 ops; (h2, ev :: evs)

def runSroaTrace : SroaLanes → List ArrayOp → SroaLanes × List ObsEvent
  | r, [] => (r, [])
  | r, op :: ops => let (r1, ev) := execSroaOp r op; let (r2, evs) := runSroaTrace r1 ops; (r2, ev :: evs)

/-- Buggy SROA definitions for negative controls. -/
def sroaGetBuggyNoOob (r : SroaLanes) (idx : Int) : Outcome Int :=
  match idx.toNat with
  | 0 => .ok r.lane0 | 1 => .ok r.lane1 | 2 => .ok r.lane2 | 3 => .ok r.lane3 | _ => .ok r.lane0

def sroaSetBuggyNoOob (r : SroaLanes) (idx : Int) (v : Int) : Outcome SroaLanes :=
  match sroaSet r idx v with | .ok r' => .ok r' | .fail .outOfBounds => .ok r

def sroaAllowedBuggyNoCrypto (g : SroaFence) : Bool :=
  decide (g.len ≤ 4) && !g.escapes && g.uniqueOwn && g.reprCompat

/-- Coupling invariant: SROA scalar lanes `r` represent heap array `h` with `len ≤ 4` and `0` allocs. -/
def LanesBisim (r : SroaLanes) (h : HeapArray) : Prop :=
  h.elems.length ≤ 4 ∧ r = packLanes h.elems

-- ============================================================================
-- Soundness Theorems
-- ============================================================================

/-- Theorem 1: `unpackLanes (packLanes xs) = xs` for any list with `xs.length ≤ 4`. -/
theorem pack_unpack_roundtrip (xs : List Int) (hlen : xs.length ≤ 4) :
    unpackLanes (packLanes xs) = xs := by
  match xs with
  | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] => rfl
  | _ :: _ :: _ :: _ :: _ :: _ => simp at hlen

/-- info: 'ZedVerify.SmallArraySroaSound.pack_unpack_roundtrip' depends on axioms: [propext] -/
#guard_msgs in #print axioms ZedVerify.SmallArraySroaSound.pack_unpack_roundtrip

/-- Theorem 2: `ArrayLen` fold on SROA lanes equals `heapArrayLen` exactly. -/
theorem sroa_len_equiv (xs : List Int) :
    sroaLen (packLanes xs) = heapArrayLen (heapArrayMake xs) := rfl

/-- info: 'ZedVerify.SmallArraySroaSound.sroa_len_equiv' depends on axioms: [propext] -/
#guard_msgs in #print axioms ZedVerify.SmallArraySroaSound.sroa_len_equiv

/-- Theorem 3: Constant-index `ArrayGet` on SROA lanes equals `heapArrayGet` for all `c : Nat`. -/
theorem sroa_get_const_equiv (xs : List Int) (hlen : xs.length ≤ 4) (c : Nat) :
    sroaGetConst (packLanes xs) c = heapArrayGet (heapArrayMake xs) (c : Int) := by
  have hnn : ¬((c : Int) < 0) := by omega
  simp only [heapArrayGet, heapArrayMake, hnn, ↓reduceIte, Int.toNat_natCast]
  match xs with
  | [] => simp [sroaGetConst, packLanes]
  | [_] => match c with | 0 => rfl | _ + 1 => simp [sroaGetConst, packLanes]
  | [_, _] =>
    match c with | 0 | 1 => rfl | n + 2 => have h : ¬(n + 2 < 2) := (by omega); simp [sroaGetConst, packLanes, h]
  | [_, _, _] =>
    match c with | 0 | 1 | 2 => rfl | n + 3 => have h : ¬(n + 3 < 3) := (by omega); simp [sroaGetConst, packLanes, h]
  | [_, _, _, _] =>
    match c with | 0 | 1 | 2 | 3 => rfl | n + 4 => have h : ¬(n + 4 < 4) := (by omega); simp [sroaGetConst, packLanes, h]
  | _ :: _ :: _ :: _ :: _ :: _ => simp at hlen

/-- info: 'ZedVerify.SmallArraySroaSound.sroa_get_const_equiv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.SmallArraySroaSound.sroa_get_const_equiv

/-- Theorem 4: Dynamic-index `ArrayGet` on SROA lanes equals `heapArrayGet` for all `idx : Int`. -/
theorem sroa_get_dyn_equiv (xs : List Int) (hlen : xs.length ≤ 4) (idx : Int) :
    sroaGetDyn (packLanes xs) idx = heapArrayGet (heapArrayMake xs) idx := by
  by_cases hneg : idx < 0
  · simp [sroaGetDyn, heapArrayGet, hneg]
  · have hEq : idx = (idx.toNat : Int) := by omega
    rw [hEq]
    have hnn : ¬((idx.toNat : Int) < 0) := by omega
    simp only [sroaGetDyn, hnn, ↓reduceIte, Int.toNat_natCast]
    exact sroa_get_const_equiv xs hlen idx.toNat

/-- info: 'ZedVerify.SmallArraySroaSound.sroa_get_dyn_equiv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.SmallArraySroaSound.sroa_get_dyn_equiv

/-- Theorem 5: `ArraySet` preserves `LanesBisim` and agrees on `#outOfBounds` vs `ok` with `0` allocs. -/
theorem sroa_set_bisim (r : SroaLanes) (h : HeapArray) (hb : LanesBisim r h) (idx v : Int) :
    (sroaSet r idx v = .fail .outOfBounds ∧ heapArraySet h idx v = .fail .outOfBounds) ∨
    (∃ r' h', sroaSet r idx v = .ok r' ∧ heapArraySet h idx v = .ok h' ∧
      LanesBisim r' h' ∧ r'.allocs = 0) := by
  rcases hb with ⟨hlen, rfl⟩
  by_cases hneg : idx < 0
  · left; simp [sroaSet, heapArraySet, hneg]
  · by_cases hlt : idx.toNat < h.elems.length
    · right
      refine ⟨packLanes (h.elems.set idx.toNat v), { elems := h.elems.set idx.toNat v, rc := 1 },
        ?_, by simp [heapArraySet, hneg, hlt], ⟨by simp [hlen], rfl⟩, rfl⟩
      rcases h with ⟨xs, _⟩
      simp only at hlen hlt ⊢
      match xs with
      | [] => simp at hlt
      | [_] =>
        have h : idx.toNat = 0 := by simp at hlt; omega
        simp [sroaSet, packLanes, hneg, h]
      | [_, _] =>
        have h2 : idx.toNat = 0 ∨ idx.toNat = 1 := by simp at hlt; omega
        rcases h2 with h | h <;> simp [sroaSet, packLanes, hneg, h]
      | [_, _, _] =>
        have h3 : idx.toNat = 0 ∨ idx.toNat = 1 ∨ idx.toNat = 2 := by simp at hlt; omega
        rcases h3 with h | h | h <;> simp [sroaSet, packLanes, hneg, h]
      | [_, _, _, _] =>
        have h4 : idx.toNat = 0 ∨ idx.toNat = 1 ∨ idx.toNat = 2 ∨ idx.toNat = 3 := by simp at hlt; omega
        rcases h4 with h | h | h | h <;> simp [sroaSet, packLanes, hneg, h]
      | _ :: _ :: _ :: _ :: _ :: _ => simp at hlen
    · left; simp [sroaSet, heapArraySet, packLanes, hneg, hlt]

/-- info: 'ZedVerify.SmallArraySroaSound.sroa_set_bisim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.SmallArraySroaSound.sroa_set_bisim

/-- Theorem 6: `ElseHandle { ArrayGet(arr, idx) }` on SROA lanes matches heap semantics for all `idx`. -/
theorem sroa_else_handle_get_equiv (xs : List Int) (hlen : xs.length ≤ 4) (idx fb : Int) :
    elseHandle (sroaGetDyn (packLanes xs) idx) fb =
    elseHandle (heapArrayGet (heapArrayMake xs) idx) fb := by
  rw [sroa_get_dyn_equiv xs hlen idx]

/-- info: 'ZedVerify.SmallArraySroaSound.sroa_else_handle_get_equiv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.SmallArraySroaSound.sroa_else_handle_get_equiv

/-- Theorem 7: When `idx` is out of bounds (`idx < 0 ∨ len ≤ idx`), `ElseHandle` returns `fb`. -/
theorem sroa_else_handle_oob_propagates (xs : List Int) (hlen : xs.length ≤ 4) (idx fb : Int)
    (hoob : idx < 0 ∨ xs.length ≤ idx.toNat) :
    elseHandle (sroaGetDyn (packLanes xs) idx) fb = fb := by
  rw [sroa_else_handle_get_equiv xs hlen idx fb]
  rcases hoob with hneg | hge
  · simp [heapArrayGet, elseHandle, hneg]
  · by_cases hneg : idx < 0
    · simp [heapArrayGet, elseHandle, hneg]
    · have hnone : xs[idx.toNat]? = none := List.getElem?_eq_none hge
      simp [heapArrayGet, heapArrayMake, elseHandle, hneg, hnone]

/-- info: 'ZedVerify.SmallArraySroaSound.sroa_else_handle_oob_propagates' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.SmallArraySroaSound.sroa_else_handle_oob_propagates

/-- Theorem 8: Single-step simulation for every `ArrayOp`, preserving `LanesBisim` and `allocs = 0`. -/
theorem sroa_step_bisim (r : SroaLanes) (h : HeapArray) (hb : LanesBisim r h) (op : ArrayOp) :
    (execSroaOp r op).2 = (execHeapOp h op).2 ∧
    LanesBisim (execSroaOp r op).1 (execHeapOp h op).1 ∧
    (execSroaOp r op).1.allocs = 0 := by
  cases op with
  | len => rcases hb with ⟨hlen, rfl⟩; exact ⟨rfl, ⟨hlen, rfl⟩, rfl⟩
  | getConst c =>
    rcases hb with ⟨hlen, rfl⟩
    exact ⟨congrArg ObsEvent.getOut (sroa_get_const_equiv h.elems hlen c), ⟨hlen, rfl⟩, rfl⟩
  | getDyn idx =>
    rcases hb with ⟨hlen, rfl⟩
    exact ⟨congrArg ObsEvent.getOut (sroa_get_dyn_equiv h.elems hlen idx), ⟨hlen, rfl⟩, rfl⟩
  | set idx v =>
    rcases sroa_set_bisim r h hb idx v with ⟨hs, hh⟩ | ⟨r', h', hs, hh, hb', ha'⟩
    · rcases hb with ⟨hlen, rfl⟩
      simp only [execSroaOp, execHeapOp, hs, hh]
      exact ⟨trivial, ⟨hlen, rfl⟩, rfl⟩
    · simp only [execSroaOp, execHeapOp, hs, hh]
      exact ⟨trivial, hb', ha'⟩
  | elseGet idx fb =>
    rcases hb with ⟨hlen, rfl⟩
    exact ⟨congrArg ObsEvent.valOut (sroa_else_handle_get_equiv h.elems hlen idx fb), ⟨hlen, rfl⟩, rfl⟩
  | elseSetLen idx v fbLen =>
    rcases sroa_set_bisim r h hb idx v with ⟨hs, hh⟩ | ⟨r', h', hs, hh, hb', ha'⟩
    · rcases hb with ⟨hlen, rfl⟩
      simp only [execSroaOp, execHeapOp, hs, hh]
      exact ⟨trivial, ⟨hlen, rfl⟩, rfl⟩
    · simp only [execSroaOp, execHeapOp, hs, hh]
      rcases hb' with ⟨hlen', rfl⟩
      exact ⟨rfl, ⟨hlen', rfl⟩, ha'⟩

/-- info: 'ZedVerify.SmallArraySroaSound.sroa_step_bisim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.SmallArraySroaSound.sroa_step_bisim

/-- Theorem 9: Full trace observational equivalence across arbitrary `ArrayOp` programs with `0` allocs. -/
theorem sroa_trace_observational_equiv (xs : List Int) (hlen : xs.length ≤ 4) (ops : List ArrayOp) :
    (runSroaTrace (packLanes xs) ops).2 = (runHeapTrace (heapArrayMake xs) ops).2 ∧
    unpackLanes (runSroaTrace (packLanes xs) ops).1 = (runHeapTrace (heapArrayMake xs) ops).1.elems ∧
    (runSroaTrace (packLanes xs) ops).1.allocs = 0 := by
  suffices ∀ r h, LanesBisim r h →
      (runSroaTrace r ops).2 = (runHeapTrace h ops).2 ∧
      LanesBisim (runSroaTrace r ops).1 (runHeapTrace h ops).1 ∧
      (runSroaTrace r ops).1.allocs = 0 by
    rcases this (packLanes xs) (heapArrayMake xs) ⟨hlen, rfl⟩ with ⟨hev, ⟨hlenEnd, hrEnd⟩, halloc⟩
    exact ⟨hev, by rw [hrEnd]; exact pack_unpack_roundtrip _ hlenEnd, halloc⟩
  induction ops with
  | nil => intro r h hb; rcases hb with ⟨hl, rfl⟩; exact ⟨rfl, ⟨hl, rfl⟩, rfl⟩
  | cons op rest ih =>
    intro r h hb
    rcases sroa_step_bisim r h hb op with ⟨hev, hb1, _⟩
    rcases ih (execSroaOp r op).1 (execHeapOp h op).1 hb1 with ⟨hevs, hb2, ha2⟩
    simp only [runSroaTrace, runHeapTrace]
    exact ⟨by rw [hev, hevs], hb2, ha2⟩

/--
info: 'ZedVerify.SmallArraySroaSound.sroa_trace_observational_equiv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms ZedVerify.SmallArraySroaSound.sroa_trace_observational_equiv

/-- Theorem 10: Counted `0..k` `Theta` loop unrolling (`k ≤ 4`) over `ElseHandle { ArrayGet }` is exact. -/
theorem sroa_counted_theta_unroll_equiv (f : Int → Int → Int) (init fb : Int)
    (xs : List Int) (hlen : xs.length ≤ 4) :
    sroaUnrollTheta f init (packLanes xs) = heapCountedTheta f init fb (heapArrayMake xs) := by
  match xs with
  | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] => rfl
  | _ :: _ :: _ :: _ :: _ :: _ => simp at hlen

/-- info: 'ZedVerify.SmallArraySroaSound.sroa_counted_theta_unroll_equiv' depends on axioms: [propext] -/
#guard_msgs in #print axioms ZedVerify.SmallArraySroaSound.sroa_counted_theta_unroll_equiv

/-- Theorem 11: Unrolling `ArrayConcat(acc, ArrayMake(e_0..e_{k-1}))` into chained `ArrayPush` is exact. -/
theorem sroa_concat_push_equiv (acc xs : List Int) (hlen : xs.length ≤ 4) :
    sroaConcatPush acc (packLanes xs) = heapArrayConcat acc xs := by
  match xs with
  | [] => simp [sroaConcatPush, packLanes, heapArrayConcat]
  | [_] => simp [sroaConcatPush, packLanes, heapArrayConcat, heapArrayPush]
  | [_, _] | [_, _, _] | [_, _, _, _] =>
    simp [sroaConcatPush, packLanes, heapArrayConcat, heapArrayPush, List.append_assoc]
  | _ :: _ :: _ :: _ :: _ :: _ => simp at hlen

/-- info: 'ZedVerify.SmallArraySroaSound.sroa_concat_push_equiv' depends on axioms: [propext] -/
#guard_msgs in #print axioms ZedVerify.SmallArraySroaSound.sroa_concat_push_equiv

/-- Theorem 12: Escape fence, `@cryptosafe`, uniqueness, length cap (`≤ 4`), and repr gate reject unsound SROA. -/
theorem sroa_escape_fence_rejects (g : SroaFence)
    (hfail : g.len > 4 ∨ g.escapes = true ∨ g.inCrypto = true ∨ g.uniqueOwn = false ∨ g.reprCompat = false) :
    sroaAllowed g = false := by
  unfold sroaAllowed
  rcases hfail with hlen | hesc | hcry | huniq | hrepr
  · have hle : ¬(g.len ≤ 4) := (by omega); simp [hle]
  · simp [hesc]
  · simp [hcry]
  · simp [huniq]
  · simp [hrepr]

/-- info: 'ZedVerify.SmallArraySroaSound.sroa_escape_fence_rejects' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.SmallArraySroaSound.sroa_escape_fence_rejects

-- ============================================================================
-- Negative Controls (Counterexamples when key preconditions are dropped)
-- ============================================================================

/-- Theorem 13 (Negative Control 1 — Escape): Mutating local SROA lanes diverges from an escaped heap alias. -/
theorem neg_escape_mutation_diverges :
    let escapedHeap := heapArrayMake [10, 20]
    let localSroa := packLanes [10, 20]
    match sroaSet localSroa 0 99 with
    | .ok localSroa' => unpackLanes localSroa' ≠ escapedHeap.elems
    | .fail _ => False := by
  simp [sroaSet, packLanes, unpackLanes, heapArrayMake]

/-- info: 'ZedVerify.SmallArraySroaSound.neg_escape_mutation_diverges' depends on axioms: [propext] -/
#guard_msgs in #print axioms ZedVerify.SmallArraySroaSound.neg_escape_mutation_diverges

/-- Theorem 14 (Negative Control 2 — Dropped `#outOfBounds` on `ArrayGet`): Breaks `ElseHandle` fallback. -/
theorem neg_dropped_oob_get_diverges :
    let xs : List Int := [10, 20]
    elseHandle (sroaGetBuggyNoOob (packLanes xs) 2) (-1) ≠
    elseHandle (heapArrayGet (heapArrayMake xs) 2) (-1) := by
  decide

/-- info: 'ZedVerify.SmallArraySroaSound.neg_dropped_oob_get_diverges' depends on axioms: [propext] -/
#guard_msgs in #print axioms ZedVerify.SmallArraySroaSound.neg_dropped_oob_get_diverges

/-- Theorem 15 (Negative Control 3 — Dropped `#outOfBounds` on `ArraySet`): Silently ignoring OOB diverges. -/
theorem neg_dropped_oob_set_diverges :
    let xs : List Int := [10, 20]
    (sroaSetBuggyNoOob (packLanes xs) 5 99).isOk ≠ (heapArraySet (heapArrayMake xs) 5 99).isOk := by
  decide

/-- info: 'ZedVerify.SmallArraySroaSound.neg_dropped_oob_set_diverges' depends on axioms: [propext] -/
#guard_msgs in #print axioms ZedVerify.SmallArraySroaSound.neg_dropped_oob_set_diverges

/-- Theorem 16 (Negative Control 4 — Dropped uniqueness `rc = 1`): In-place mutation corrupts shared alias. -/
theorem neg_shared_alias_inplace_corrupts :
    let shared : HeapArray := { elems := [10, 20], rc := 2 }
    let buggyInPlace := shared.elems.set 0 99
    buggyInPlace[0]? ≠ shared.elems[0]? := by
  decide

/-- info: 'ZedVerify.SmallArraySroaSound.neg_shared_alias_inplace_corrupts' depends on axioms: [propext] -/
#guard_msgs in #print axioms ZedVerify.SmallArraySroaSound.neg_shared_alias_inplace_corrupts

/-- Theorem 17 (Negative Control 5 — Dropped `@cryptosafe` guard): Permits SROA inside `@cryptosafe`. -/
theorem neg_cryptosafe_guard_dropped_unsound :
    let g : SroaFence :=
      { len := 2, escapes := false, inCrypto := true, uniqueOwn := true, reprCompat := true }
    sroaAllowedBuggyNoCrypto g ≠ sroaAllowed g := by
  decide

/-- info: 'ZedVerify.SmallArraySroaSound.neg_cryptosafe_guard_dropped_unsound' does not depend on any axioms -/
#guard_msgs in #print axioms ZedVerify.SmallArraySroaSound.neg_cryptosafe_guard_dropped_unsound

/-- Theorem 18 (Negative Control 6 — Dropped `len ≤ 4` cap): Packing 5 elements into 4 lanes truncates. -/
theorem neg_len_over_cap_truncates :
    unpackLanes (packLanes [1, 2, 3, 4, 5]) ≠ [1, 2, 3, 4, 5] := by
  decide

/-- info: 'ZedVerify.SmallArraySroaSound.neg_len_over_cap_truncates' depends on axioms: [propext] -/
#guard_msgs in #print axioms ZedVerify.SmallArraySroaSound.neg_len_over_cap_truncates

end ZedVerify.SmallArraySroaSound
