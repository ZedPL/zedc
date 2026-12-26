/-
  Wave 66 — Zero-Trust Soundness of Wasm32 WASI & Runtime Primitives (ZED-019..ZED-022)
  (`verify/lean/GenieZed019_022WasmWasiOpsSound.lean`).
  Standalone, zero-trust Lean 4.36.0 proof (pure `Init` only; zero Mathlib; zero
  `sorry`/`admit`/`axiom`/`unsafe`/`implemented_by`/`partial`/`native_decide`):
  1. ZED-019: Wasm32 WASI Preview 1 `clock_time_get` and `fd_read` port lowering soundness
     (import signature verification, clock-ID/precision/alignment/bounds/overlap guards).
  2. ZED-020: `RangeContains` interval bounds soundness across `.exclusive`, `.inclusive`, `.openEnd`.
  3. ZED-021: Polymorphic `SeqConcat` tag-dispatched stride, u32 overflow guard, fast/slow path
     equivalence, and exact length & content preservation.
  4. ZED-022: `CastToInt` IEEE-754 finiteness guard (`|f| < +inf`), non-finite `#notFinite`
     rejection, finite in-range `i64.trunc_f64_s` soundness, and `#int` identity.
  5. Concrete executable counterexample refutations (`decide`/`rfl`) for every negative control
     and `#guard_msgs in #print axioms` kernel axiom audit.
  Aligned with `zed/backend/wasm_full/wasip1.zed`, `zed/selfhost/codegen/wasm/range.zed`,
  `zed/selfhost/codegen/wasm/prim.zed`, `zed/selfhost/codegen/s3_core/wasm_wat.zed`,
  and `zed/selfhost/codegen/s3_core/wasm_wat_core.zed`.
-/
namespace Zed019_022

/-! ## 1. ZED-019: Wasm32 WASI `clock_time_get` & `fd_read` Port Lowering Soundness -/
inductive WasmValTy where | i32 | i64 | f32 | f64 deriving DecidableEq, Repr
structure WasmFuncSig where
  params  : List WasmValTy
  results : List WasmValTy
  deriving DecidableEq, Repr
inductive WasiImportKind where | clockTimeGet | fdRead deriving DecidableEq, Repr
def expectedWasiSig : WasiImportKind → WasmFuncSig
  | .clockTimeGet => ⟨[.i32, .i64, .i32], [.i32]⟩
  | .fdRead       => ⟨[.i32, .i32, .i32, .i32], [.i32]⟩
inductive WasiLowerErr where
  | badSignature | noMemory | badClockId | badAlign | badFd | badIovLen | outOfBounds | overlap
  deriving DecidableEq, Repr
inductive WasiLowerRes (α : Type) where | ok (val : α) | err (e : WasiLowerErr)
  deriving DecidableEq, Repr
structure WasiModuleEnv where
  hasMemory : Bool
  memSize   : Nat
  clockSig  : WasmFuncSig
  fdReadSig : WasmFuncSig
  deriving DecidableEq, Repr
structure ClockTimeReq where
  clockId   : Int
  precision : Int
  outPtr    : Int
  deriving DecidableEq, Repr
structure FdReadReq where
  fd       : Int
  iovsPtr  : Int
  iovsLen  : Int
  bufPtr   : Int
  bufLen   : Nat
  nreadPtr : Int
  deriving DecidableEq, Repr
def WASI_CLOCK_REALTIME : Int := 0
def WASI_CLOCK_MONOTONIC : Int := 1
def validateClockTimeReq (env : WasiModuleEnv) (req : ClockTimeReq) : WasiLowerRes Nat :=
  if !env.hasMemory then .err .noMemory
  else if env.clockSig != expectedWasiSig .clockTimeGet then .err .badSignature
  else if (req.clockId != WASI_CLOCK_REALTIME && req.clockId != WASI_CLOCK_MONOTONIC) ||
          req.precision < 0 then .err .badClockId
  else if req.outPtr < 0 || req.outPtr % 8 != 0 then .err .badAlign
  else if req.outPtr.toNat + 8 > env.memSize then .err .outOfBounds
  else .ok req.outPtr.toNat
def disjointRanges (a aLen b bLen : Nat) : Bool := decide (a + aLen ≤ b ∨ b + bLen ≤ a)
def validateFdReadReq (env : WasiModuleEnv) (req : FdReadReq) : WasiLowerRes (Nat × Nat × Nat) :=
  if !env.hasMemory then .err .noMemory
  else if env.fdReadSig != expectedWasiSig .fdRead then .err .badSignature
  else if req.fd < 0 then .err .badFd
  else if req.iovsLen < 1 then .err .badIovLen
  else if req.iovsPtr < 0 || req.iovsPtr % 4 != 0 ||
          req.nreadPtr < 0 || req.nreadPtr % 4 != 0 || req.bufPtr < 0 then .err .badAlign
  else
    let ip := req.iovsPtr.toNat; let il := req.iovsLen.toNat
    let bp := req.bufPtr.toNat;  let np := req.nreadPtr.toNat
    if ip + 8 * il > env.memSize || bp + req.bufLen > env.memSize || np + 4 > env.memSize then
      .err .outOfBounds
    else if !disjointRanges bp req.bufLen np 4 then .err .overlap
    else .ok (ip, bp, np)
structure WasiHostClock where
  errno     : Nat
  timestamp : Int
  deriving DecidableEq, Repr
structure WasiHostRead where
  errno : Nat
  bytes : List Nat
  deriving DecidableEq, Repr
inductive WasiExecOut (α : Type) where
  | ok (v : α) | hostErr (errno : Nat) | trapMem deriving DecidableEq, Repr
def evalClockLowered (memSize outPtr : Nat) (host : WasiHostClock) : WasiExecOut Int :=
  if outPtr % 8 ≠ 0 ∨ outPtr + 8 > memSize then .trapMem
  else if host.errno == 0 then .ok host.timestamp else .hostErr host.errno
def evalClockHigh (host : WasiHostClock) : WasiExecOut Int :=
  if host.errno == 0 then .ok host.timestamp else .hostErr host.errno
def evalFdReadLowered (memSize bp bufLen np : Nat) (host : WasiHostRead) :
    WasiExecOut (List Nat) :=
  if np % 4 ≠ 0 ∨ bp + bufLen > memSize ∨ np + 4 > memSize ∨ !disjointRanges bp bufLen np 4 then
    .trapMem
  else if host.errno == 0 then .ok (host.bytes.take bufLen) else .hostErr host.errno
def evalFdReadHigh (bufLen : Nat) (host : WasiHostRead) : WasiExecOut (List Nat) :=
  if host.errno == 0 then .ok (host.bytes.take bufLen) else .hostErr host.errno

/-- Theorem 1 (ZED-019 `clock_time_get` Lowering Soundness): -/
theorem clock_time_get_lowering_sound (env : WasiModuleEnv) (req : ClockTimeReq)
    (outPtr : Nat) (host : WasiHostClock) (hv : validateClockTimeReq env req = .ok outPtr) :
    env.hasMemory = true ∧ env.clockSig = expectedWasiSig .clockTimeGet ∧
    (req.clockId = WASI_CLOCK_REALTIME ∨ req.clockId = WASI_CLOCK_MONOTONIC) ∧
    0 ≤ req.precision ∧ outPtr % 8 = 0 ∧ outPtr + 8 ≤ env.memSize ∧
    evalClockLowered env.memSize outPtr host = evalClockHigh host := by
  unfold validateClockTimeReq at hv
  split at hv; · cases hv
  split at hv; · cases hv
  split at hv; · cases hv
  split at hv; · cases hv
  split at hv; · cases hv
  rename_i hmem hsig hclk hal hbd
  injection hv with hptr
  have hmem' : env.hasMemory = true := by cases h : env.hasMemory <;> simp_all
  have hsig' : env.clockSig = expectedWasiSig .clockTimeGet := by
    simp only [bne_iff_ne, ne_eq, Decidable.not_not] at hsig; exact hsig
  have hclk' : (req.clockId = WASI_CLOCK_REALTIME ∨ req.clockId = WASI_CLOCK_MONOTONIC) ∧
      0 ≤ req.precision := by
    simp only [Bool.or_eq_true, Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq,
      not_or, not_and, Decidable.not_not] at hclk
    refine ⟨?_, by omega⟩
    by_cases h0 : req.clockId = WASI_CLOCK_REALTIME
    · exact Or.inl h0
    · exact Or.inr (hclk.1 h0)
  have hal' : ¬ (req.outPtr < 0) ∧ req.outPtr % 8 = 0 := by
    simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq, not_or,
      Decidable.not_not] at hal; exact hal
  have hnat_mod : outPtr % 8 = 0 := by rw [← hptr]; omega
  have hbd' : outPtr + 8 ≤ env.memSize := by rw [← hptr]; omega
  refine ⟨hmem', hsig', hclk'.1, hclk'.2, hnat_mod, hbd', ?_⟩
  unfold evalClockLowered evalClockHigh
  have hno : ¬ (outPtr % 8 ≠ 0 ∨ outPtr + 8 > env.memSize) := by omega
  simp [hno]

/-- Theorem 2 (ZED-019 `fd_read` Lowering Soundness): -/
theorem fd_read_lowering_sound (env : WasiModuleEnv) (req : FdReadReq)
    (ip bp np : Nat) (host : WasiHostRead) (hv : validateFdReadReq env req = .ok (ip, bp, np)) :
    env.hasMemory = true ∧ env.fdReadSig = expectedWasiSig .fdRead ∧
    0 ≤ req.fd ∧ 1 ≤ req.iovsLen ∧ np % 4 = 0 ∧
    bp + req.bufLen ≤ env.memSize ∧ np + 4 ≤ env.memSize ∧
    disjointRanges bp req.bufLen np 4 = true ∧
    evalFdReadLowered env.memSize bp req.bufLen np host = evalFdReadHigh req.bufLen host ∧
    (∀ bs, evalFdReadLowered env.memSize bp req.bufLen np host = .ok bs →
      bs.length ≤ req.bufLen) := by
  unfold validateFdReadReq at hv
  split at hv; · cases hv
  split at hv; · cases hv
  split at hv; · cases hv
  split at hv; · cases hv
  split at hv; · cases hv
  dsimp only at hv
  split at hv; · cases hv
  split at hv; · cases hv
  rename_i hmem hsig hfd hiov hal hbd hdisj
  injection hv with hpair
  have hbp : req.bufPtr.toNat = bp := congrArg (fun p => p.2.1) hpair
  have hnp : req.nreadPtr.toNat = np := congrArg (fun p => p.2.2) hpair
  have hmem' : env.hasMemory = true := by cases h : env.hasMemory <;> simp_all
  have hsig' : env.fdReadSig = expectedWasiSig .fdRead := by
    simp only [bne_iff_ne, ne_eq, Decidable.not_not] at hsig; exact hsig
  have hal' : ¬ (req.iovsPtr < 0) ∧ req.iovsPtr % 4 = 0 ∧ ¬ (req.nreadPtr < 0) ∧
      req.nreadPtr % 4 = 0 ∧ ¬ (req.bufPtr < 0) := by
    simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq, not_or,
      Decidable.not_not] at hal
    exact ⟨hal.1.1.1.1, hal.1.1.1.2, hal.1.1.2, hal.1.2, hal.2⟩
  have hnp4 : np % 4 = 0 := by rw [← hnp]; omega
  have hbd' : bp + req.bufLen ≤ env.memSize ∧ np + 4 ≤ env.memSize := by
    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hbd; rw [← hbp, ← hnp]; omega
  have hdisj' : disjointRanges bp req.bufLen np 4 = true := by
    rw [← hbp, ← hnp]
    cases h : disjointRanges req.bufPtr.toNat req.bufLen req.nreadPtr.toNat 4
    · simp [h] at hdisj
    · rfl
  have heval : evalFdReadLowered env.memSize bp req.bufLen np host =
      evalFdReadHigh req.bufLen host := by
    unfold evalFdReadLowered evalFdReadHigh
    have hno : ¬ (np % 4 ≠ 0 ∨ bp + req.bufLen > env.memSize ∨ np + 4 > env.memSize ∨
        (!disjointRanges bp req.bufLen np 4) = true) := by
      rw [hdisj']; simp only [Bool.not_true, Bool.false_eq_true, or_false]; omega
    simp only [hno, ↓reduceIte]
  refine ⟨hmem', hsig', by omega, by omega, hnp4, hbd'.1, hbd'.2, hdisj', heval, ?_⟩
  intro bs hbs; rw [heval] at hbs; unfold evalFdReadHigh at hbs
  split at hbs
  · injection hbs with heq; rw [← heq]; exact List.length_take_le req.bufLen host.bytes
  · cases hbs

/-! ## 2. ZED-020: `RangeContains` Interval Bounds Soundness -/
inductive RangeKind where | exclusive | inclusive | openEnd deriving DecidableEq, Repr
structure IntRange where
  lo   : Int
  hi   : Int
  kind : RangeKind
  deriving DecidableEq, Repr
def RangeKind.toFlag : RangeKind → Int | .exclusive => 0 | .inclusive => 1 | .openEnd => 2
def IntRange.mem (r : IntRange) (v : Int) : Prop :=
  match r.kind with
  | .exclusive => r.lo ≤ v ∧ v < r.hi
  | .inclusive => r.lo ≤ v ∧ v ≤ r.hi
  | .openEnd   => r.lo ≤ v
/-- Exact mirror of `wasm_wat.zed` `$range_contains(r, v)`. -/
def wasmRangeContains (r : IntRange) (v : Int) : Bool :=
  let fl := r.kind.toFlag
  if v < r.lo then false else if fl == 2 then true
  else if fl == 1 then decide (v ≤ r.hi) else decide (v < r.hi)
def rangeLen (r : IntRange) : Option Nat :=
  match r.kind with
  | .exclusive => some (if r.hi ≤ r.lo then 0 else (r.hi - r.lo).toNat)
  | .inclusive => some (if r.hi < r.lo then 0 else (r.hi - r.lo + 1).toNat)
  | .openEnd   => none

theorem wasmRangeContains_iff_mem (r : IntRange) (v : Int) :
    wasmRangeContains r v = true ↔ r.mem v := by
  cases hk : r.kind <;> unfold wasmRangeContains IntRange.mem <;>
    simp [hk, RangeKind.toFlag] <;> omega

theorem wasmRangeContains_empty_exclusive (lo hi v : Int) (h : hi ≤ lo) :
    wasmRangeContains ⟨lo, hi, .exclusive⟩ v = false := by
  cases hb : wasmRangeContains ⟨lo, hi, .exclusive⟩ v
  · rfl
  · have hm := (wasmRangeContains_iff_mem ⟨lo, hi, .exclusive⟩ v).mp hb
    simp [IntRange.mem] at hm; omega

theorem wasmRangeContains_empty_inclusive (lo hi v : Int) (h : hi < lo) :
    wasmRangeContains ⟨lo, hi, .inclusive⟩ v = false := by
  cases hb : wasmRangeContains ⟨lo, hi, .inclusive⟩ v
  · rfl
  · have hm := (wasmRangeContains_iff_mem ⟨lo, hi, .inclusive⟩ v).mp hb
    simp [IntRange.mem] at hm; omega

theorem wasmRangeContains_iff_exists_index (r : IntRange) (n : Nat) (v : Int)
    (hlen : rangeLen r = some n) :
    wasmRangeContains r v = true ↔ ∃ idx : Nat, idx < n ∧ r.lo + (idx : Int) = v := by
  rw [wasmRangeContains_iff_mem]
  cases hk : r.kind <;> simp [rangeLen, hk] at hlen
  · subst hlen; unfold IntRange.mem; simp only [hk]; constructor
    · intro ⟨hlo, hhi⟩; refine ⟨(v - r.lo).toNat, ?_, ?_⟩ <;> (try split) <;> omega
    · intro ⟨idx, hlt, heq⟩; split at hlt <;> omega
  · subst hlen; unfold IntRange.mem; simp only [hk]; constructor
    · intro ⟨hlo, hhi⟩; refine ⟨(v - r.lo).toNat, ?_, ?_⟩ <;> (try split) <;> omega
    · intro ⟨idx, hlt, heq⟩; split at hlt <;> omega

/-! ## 3. ZED-021: Polymorphic `SeqConcat` Stride & Length Preservation Soundness -/
def U32_MAX : Nat := 4294967295
inductive SeqTag where | str | bytes | array | tuple deriving DecidableEq, Repr
def SeqTag.code : SeqTag → Nat | .str => 3 | .bytes => 4 | .array => 7 | .tuple => 8
def wasmSeqStride (t : SeqTag) : Nat := if t.code ≥ 7 then 8 else 1
def expectedStride : SeqTag → Nat | .str | .bytes => 1 | .array | .tuple => 8
structure WasmSeq where
  tag   : SeqTag
  elems : List Nat
  cap   : Nat
  used  : Nat
  deriving DecidableEq, Repr
def WasmSeq.len (s : WasmSeq) : Nat := s.elems.length
inductive ConcatOutcome where
  | ok (res : WasmSeq) (stride : Nat) | trapOverflow | trapTagMismatch deriving DecidableEq, Repr
/-- Exact mirror of `wasm_wat_core.zed` `$concat(a, b, stride)` (fast in-place & realloc paths). -/
def wasmSeqConcat (a b : WasmSeq) : ConcatOutcome :=
  if a.tag ≠ b.tag then .trapTagMismatch
  else
    let stride := wasmSeqStride a.tag; let na := a.len; let nb := b.len
    if nb == 0 then .ok a stride
    else if na + nb > U32_MAX then .trapOverflow
    else
      let tot := na + nb
      if na == a.used && tot ≤ a.cap then .ok ⟨a.tag, a.elems ++ b.elems, a.cap, tot⟩ stride
      else
        let cap' := max tot (if a.cap < 268435456 then a.cap * 2 else tot)
        .ok ⟨a.tag, a.elems ++ b.elems, cap', tot⟩ stride

theorem wasmSeqStride_sound (t : SeqTag) : wasmSeqStride t = expectedStride t := by cases t <;> rfl

theorem wasmSeqConcat_sound (a b : WasmSeq)
    (htag : a.tag = b.tag) (hcap : a.len ≤ a.cap) (hfit : a.len + b.len ≤ U32_MAX) :
    ∃ res : WasmSeq,
      wasmSeqConcat a b = .ok res (expectedStride a.tag) ∧
      res.len = a.len + b.len ∧ res.elems = a.elems ++ b.elems ∧
      res.tag = a.tag ∧ res.len ≤ res.cap := by
  unfold wasmSeqConcat
  have hne : ¬ (a.tag ≠ b.tag) := Decidable.not_not.mpr htag
  simp only [hne, ↓reduceIte, wasmSeqStride_sound]
  by_cases hnb : b.len = 0
  · have hbe : b.elems = [] := List.eq_nil_of_length_eq_zero hnb
    refine ⟨a, ?_, ?_, ?_, rfl, hcap⟩
    · simp [hnb]
    · simp [WasmSeq.len, hbe]
    · simp [hbe]
  · have hnotov : ¬ (a.len + b.len > U32_MAX) := by omega
    simp only [beq_iff_eq, hnb, ↓reduceIte, hnotov]
    split
    · rename_i hfast
      have hle : a.len + b.len ≤ a.cap := by
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hfast; exact hfast.2
      exact ⟨_, rfl, List.length_append, rfl, rfl, by simpa [WasmSeq.len] using hle⟩
    · refine ⟨_, rfl, List.length_append, rfl, rfl, ?_⟩
      simp only [WasmSeq.len, List.length_append]; exact Nat.le_max_left _ _

theorem wasmSeqConcat_overflow_traps (a b : WasmSeq)
    (htag : a.tag = b.tag) (hnb : 0 < b.len) (hov : a.len + b.len > U32_MAX) :
    wasmSeqConcat a b = .trapOverflow := by
  unfold wasmSeqConcat
  have hne : ¬ (a.tag ≠ b.tag) := Decidable.not_not.mpr htag
  have hnb0 : ¬ (b.len = 0) := by omega
  simp [hne, hnb0, hov]

/-! ## 4. ZED-022: `CastToInt` Finiteness Checking & Truncation Soundness -/
def I64_MIN : Int := -(2 ^ 63 : Int)
def I64_MAX : Int := (2 ^ 63 : Int) - 1
inductive F64Class where
  | zero (neg : Bool) | subnormal (neg : Bool) | normal (truncVal : Int) | inf (neg : Bool) | nan
  deriving DecidableEq, Repr
def F64Class.isFinite : F64Class → Bool
  | .zero _ | .subnormal _ | .normal _ => true | .inf _ | .nan => false
def f64AbsLtInf : F64Class → Bool
  | .zero _ | .subnormal _ | .normal _ => true | .inf _ | .nan => false
def F64Class.truncInt : F64Class → Option Int
  | .zero _ | .subnormal _ => some 0 | .normal n => some n | .inf _ | .nan => none
def F64Class.inI64TruncDomain : F64Class → Bool
  | .zero _ | .subnormal _ => true
  | .normal n => decide (I64_MIN ≤ n ∧ n ≤ I64_MAX)
  | .inf _ | .nan => false
inductive CastIntOut where | intVal (n : Int) | notFinite | trapWasm deriving DecidableEq, Repr
inductive WasmCastArg where | vInt (n : Int) | vF64 (f : F64Class) deriving DecidableEq, Repr
def wasmCastToInt : WasmCastArg → CastIntOut
  | .vInt n => .intVal n
  | .vF64 f =>
    if f64AbsLtInf f then
      match f.truncInt with
      | some n => if decide (I64_MIN ≤ n ∧ n ≤ I64_MAX) then .intVal n else .trapWasm
      | none   => .trapWasm
    else .notFinite
def kernelCastToInt : WasmCastArg → CastIntOut
  | .vInt n => .intVal n
  | .vF64 f => match f.truncInt with | some n => .intVal n | none => .notFinite

theorem f64AbsLtInf_iff_isFinite (f : F64Class) : f64AbsLtInf f = true ↔ f.isFinite = true := by
  cases f <;> simp [f64AbsLtInf, F64Class.isFinite]
theorem wasmCastToInt_nonfinite (f : F64Class) (hnf : f.isFinite = false) :
    wasmCastToInt (.vF64 f) = .notFinite ∧ kernelCastToInt (.vF64 f) = .notFinite := by
  cases f <;> simp [F64Class.isFinite] at hnf <;>
    simp [wasmCastToInt, kernelCastToInt, f64AbsLtInf, F64Class.truncInt]
theorem wasmCastToInt_finite_in_i64_sound (f : F64Class) (hdom : f.inI64TruncDomain = true) :
    wasmCastToInt (.vF64 f) = kernelCastToInt (.vF64 f) ∧
    ∃ n : Int, wasmCastToInt (.vF64 f) = .intVal n ∧ I64_MIN ≤ n ∧ n ≤ I64_MAX := by
  cases f with
  | zero _      => exact ⟨rfl, 0, rfl, by decide, by decide⟩
  | subnormal _ => exact ⟨rfl, 0, rfl, by decide, by decide⟩
  | normal n    =>
    simp only [F64Class.inI64TruncDomain, decide_eq_true_eq] at hdom
    simp [wasmCastToInt, kernelCastToInt, f64AbsLtInf, F64Class.truncInt, hdom]
  | inf _ | nan => simp [F64Class.inI64TruncDomain] at hdom
theorem wasmCastToInt_int_identity (n : Int) : wasmCastToInt (.vInt n) = .intVal n := rfl

/-! ## 5. Unified ZED-019..ZED-022 Master Soundness Theorem -/
theorem zed019_022_wasm_wasi_ops_sound
    (env : WasiModuleEnv) (creq : ClockTimeReq) (outPtr : Nat) (chost : WasiHostClock)
    (hc : validateClockTimeReq env creq = .ok outPtr)
    (r : IntRange) (v : Int)
    (a b : WasmSeq) (htag : a.tag = b.tag) (hcap : a.len ≤ a.cap)
    (hfit : a.len + b.len ≤ U32_MAX) (f : F64Class) (hdom : f.inI64TruncDomain = true) :
    (evalClockLowered env.memSize outPtr chost = evalClockHigh chost) ∧
    (wasmRangeContains r v = true ↔ r.mem v) ∧
    (∃ res, wasmSeqConcat a b = .ok res (expectedStride a.tag) ∧ res.len = a.len + b.len) ∧
    (wasmCastToInt (.vF64 f) = kernelCastToInt (.vF64 f)) := by
  refine ⟨(clock_time_get_lowering_sound env creq outPtr chost hc).2.2.2.2.2.2,
    wasmRangeContains_iff_mem r v, ?_, (wasmCastToInt_finite_in_i64_sound f hdom).1⟩
  rcases wasmSeqConcat_sound a b htag hcap hfit with ⟨res, hok, hlen, _⟩; exact ⟨res, hok, hlen⟩

/-! ## 6. Concrete Executable Counterexample Refutations (`decide` / `rfl`) -/
def goodWasiEnv : WasiModuleEnv :=
  ⟨true, 65536, expectedWasiSig .clockTimeGet, expectedWasiSig .fdRead⟩
theorem ce1_clock_misaligned_out_ptr_refuted :
    validateClockTimeReq goodWasiEnv ⟨1, 1, 4⟩ = .err .badAlign ∧
    evalClockLowered 65536 4 ⟨0, 12345⟩ = .trapMem := by decide
theorem ce2_clock_bad_signature_and_clock_id_refuted :
    let badEnv : WasiModuleEnv :=
      ⟨true, 65536, ⟨[.i32, .i32, .i32], [.i32]⟩, expectedWasiSig .fdRead⟩
    validateClockTimeReq badEnv ⟨1, 1, 16⟩ = .err .badSignature ∧
    validateClockTimeReq goodWasiEnv ⟨2, 1, 16⟩ = .err .badClockId ∧
    validateClockTimeReq goodWasiEnv ⟨1, -1, 16⟩ = .err .badClockId := by decide
theorem ce3_fd_read_overlap_and_oob_refuted :
    validateFdReadReq goodWasiEnv ⟨0, 64, 1, 100, 32, 108⟩ = .err .overlap ∧
    evalFdReadLowered 65536 100 32 108 ⟨0, [65, 66]⟩ = .trapMem ∧
    validateFdReadReq goodWasiEnv ⟨0, 64, 1, 65520, 32, 16⟩ = .err .outOfBounds := by decide
def buggyExclusiveRangeContains (r : IntRange) (v : Int) : Bool := decide (r.lo ≤ v ∧ v ≤ r.hi)
theorem ce4_range_contains_off_by_one_refuted :
    let rExc : IntRange := ⟨1, 5, .exclusive⟩; let rOpen : IntRange := ⟨3, 0, .openEnd⟩
    wasmRangeContains rExc 5 = false ∧ buggyExclusiveRangeContains rExc 5 = true ∧
    wasmRangeContains rOpen 2 = false ∧ wasmRangeContains rOpen 99 = true := by decide
def uncheckedU32Add (a b : Nat) : Nat := (a + b) % (2 ^ 32)
theorem ce5_seq_concat_u32_wrap_and_stride_refuted :
    uncheckedU32Add 4294967280 32 = 16 ∧ uncheckedU32Add 4294967280 32 ≠ 4294967280 + 32 ∧
    wasmSeqStride .array = 8 ∧ wasmSeqStride .str = 1 ∧
    wasmSeqStride .array ≠ wasmSeqStride .str := by decide
def buggyPosInfOnlyCast (f : F64Class) : CastIntOut :=
  if f == .inf false then .notFinite
  else match f.truncInt with
    | some n => if decide (I64_MIN ≤ n ∧ n ≤ I64_MAX) then .intVal n else .trapWasm
    | none   => .trapWasm
theorem ce6_cast_to_int_nonfinite_and_range_refuted :
    wasmCastToInt (.vF64 .nan) = .notFinite ∧ wasmCastToInt (.vF64 (.inf true)) = .notFinite ∧
    wasmCastToInt (.vF64 (.inf false)) = .notFinite ∧ buggyPosInfOnlyCast .nan = .trapWasm ∧
    buggyPosInfOnlyCast (.inf true) = .trapWasm ∧
    wasmCastToInt (.vF64 (.normal (2 ^ 63 : Int))) = .trapWasm := by decide

/-! ## 7. Zero-Trust Kernel Axiom Audit (`#guard_msgs in #print axioms`) -/
/--
info: 'Zed019_022.clock_time_get_lowering_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms clock_time_get_lowering_sound
/--
info: 'Zed019_022.fd_read_lowering_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms fd_read_lowering_sound
/--
info: 'Zed019_022.wasmRangeContains_iff_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms wasmRangeContains_iff_mem
/--
info: 'Zed019_022.wasmSeqConcat_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms wasmSeqConcat_sound
/--
info: 'Zed019_022.wasmCastToInt_finite_in_i64_sound' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in #print axioms wasmCastToInt_finite_in_i64_sound
/--
info: 'Zed019_022.zed019_022_wasm_wasi_ops_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms zed019_022_wasm_wasi_ops_sound
end Zed019_022
