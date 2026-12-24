/-
  Straight-Line 2-Wide / 4-Wide `f64` SLP Vectorization & Beyond-Perceus
  Loop-Carried Flat-Array Uniqueness Hoisting — Formal Zero-Trust Lean 4.36.0 Proofs

  Repository: ZedPL/zedc (pure-Zed self-hosted compiler)
  Module: verify/lean/SlpArrUniqSound.lean

  Standalone, zero-import, zero-trust (`--trust=0 -DwarningAsError=true`) formalization:

    Part 1 — Straight-Line 2-Wide / 4-Wide `f64` SLP Vectorization & Cross-Base Aliasing
             (modeling `zed/selfhost/stage1_driver/ir_opt_slp_f64.zed`)
      * `execProg_mem_unchanged_of_no_stores`
      * `slp_4wide_loads_before_stores_sound`
      * `slp_4wide_any_nostore_prefix_sound`
      * `slp_4wide_disjoint_bases_sound`
      * `slp_2wide_broadcast_sound`
      * `neg_slp_interleaved_cross_base_alias_unsound` (Negative Control 1)

    Part 2 — Beyond-Perceus Loop-Carried Flat-Array Uniqueness Hoisting
             (modeling `zed/selfhost/stage1_driver/ir_opt_arr_uniq.zed`)
      * `arr_uniq_in_place_preserves_hdr`
      * `arr_uniq_hoist_loop_sound`
      * `arr_uniq_hoist_fast_path_zero_alloc`
      * `neg_arr_uniq_shared_rc2_unsound` (Negative Control 2)
      * `neg_arr_uniq_oob_without_reset_unsound` (Negative Control 3)

  Verify with:
    lean --trust=0 -DwarningAsError=true verify/lean/SlpArrUniqSound.lean
-/

namespace ZedVerify.SlpArrUniqSound

/-!
===============================================================================
Part 1 — Straight-Line 2-Wide / 4-Wide `f64` SLP Vectorization & Aliasing
         (modeling `zed/selfhost/stage1_driver/ir_opt_slp_f64.zed`)
===============================================================================
-/

/-- Flat byte-addressed heap mapping byte addresses to abstract IEEE-754 `f64` values.
    No commutativity, associativity, or algebraic laws are assumed on `Val` or `fop`. -/
abbrev Mem (Val : Type) := Nat → Val

/-- 2-wide (`f64x2`, SSE2/AVX `xmm`) vector register value. -/
structure Vec2 (Val : Type) where
  l0 : Val
  l1 : Val
  deriving DecidableEq, Repr

/-- 4-wide (`f64x4`, AVX `ymm`) vector register value. -/
structure Vec4 (Val : Type) where
  l0 : Val
  l1 : Val
  l2 : Val
  l3 : Val
  deriving DecidableEq, Repr

/-- Load one 8-byte `f64` lane from flat byte-addressed heap `m` at byte address `addr`. -/
def ld {Val : Type} (m : Mem Val) (addr : Nat) : Val := m addr

/-- Store one 8-byte `f64` lane `v` into flat byte-addressed heap `m` at byte address `addr`. -/
def st {Val : Type} (m : Mem Val) (addr : Nat) (v : Val) : Mem Val :=
  fun a => if a = addr then v else m a

/-- 4-wide contiguous vector load (`vmovupd ymm, [base]`, byte offsets `0, 8, 16, 24`). -/
def vld4 {Val : Type} (m : Mem Val) (base : Nat) : Vec4 Val :=
  { l0 := ld m (base + 0)
    l1 := ld m (base + 8)
    l2 := ld m (base + 16)
    l3 := ld m (base + 24) }

/-- 4-wide lane-wise vector binary op (`vaddpd` / `vsubpd` / `vmulpd` / `vdivpd`). -/
def vop4 {Val : Type} (fop : Val → Val → Val) (a b : Vec4 Val) : Vec4 Val :=
  { l0 := fop a.l0 b.l0
    l1 := fop a.l1 b.l1
    l2 := fop a.l2 b.l2
    l3 := fop a.l3 b.l3 }

/-- 4-wide contiguous vector store (`vmovupd [base], ymm`, byte offsets `0, 8, 16, 24`). -/
def vst4 {Val : Type} (m : Mem Val) (base : Nat) (v : Vec4 Val) : Mem Val :=
  let m1 := st m  (base + 0)  v.l0
  let m2 := st m1 (base + 8)  v.l1
  let m3 := st m2 (base + 16) v.l2
  st m3 (base + 24) v.l3

/-- 2-wide contiguous vector load (`vmovupd xmm, [base]`, byte offsets `0, 8`). -/
def vmovupdLd2 {Val : Type} (m : Mem Val) (base : Nat) : Vec2 Val :=
  { l0 := ld m (base + 0)
    l1 := ld m (base + 8) }

/-- 2-wide scalar broadcast (`vmovddup xmm, xmm_s`): duplicates scalar `s` across both lanes. -/
def vmovddup {Val : Type} (s : Val) : Vec2 Val :=
  { l0 := s, l1 := s }

/-- 2-wide lane-wise vector binary op (`voppd`). -/
def voppd {Val : Type} (fop : Val → Val → Val) (a b : Vec2 Val) : Vec2 Val :=
  { l0 := fop a.l0 b.l0
    l1 := fop a.l1 b.l1 }

/-- 2-wide contiguous vector store (`vmovupd [base], xmm`, byte offsets `0, 8`). -/
def vmovupdSt2 {Val : Type} (m : Mem Val) (base : Nat) (v : Vec2 Val) : Mem Val :=
  let m1 := st m (base + 0) v.l0
  st m1 (base + 8) v.l1

/-- Straight-line scalar & SIMD `f64` IR instructions modeled by `ir_opt_slp_f64.zed`. -/
inductive SlpInst where
  | sLd     (rd base off : Nat)
  | sOp     (rd ra rb : Nat)
  | sSt     (base off rs : Nat)
  | vLd4    (vd base : Nat)
  | vOp4    (vd va vb : Nat)
  | vSt4    (base vs : Nat)
  | vLd2    (vd base : Nat)
  | vBcast2 (vd rs : Nat)
  | vOp2    (vd va vb : Nat)
  | vSt2    (base vs : Nat)
  deriving DecidableEq, Repr

/-- Register + vector-register + flat byte-addressed heap state for straight-line SLP execution. -/
structure SlpState (Val : Type) where
  mem  : Mem Val
  regs : Nat → Val
  v2   : Nat → Vec2 Val
  v4   : Nat → Vec4 Val

/-- Functional register-file update. -/
def setReg {α : Type} (f : Nat → α) (k : Nat) (v : α) : Nat → α :=
  fun i => if i = k then v else f i

/-- Single-instruction step of straight-line `f64` scalar/SIMD execution. -/
def execInst {Val : Type} (fop : Val → Val → Val)
    (s : SlpState Val) : SlpInst → SlpState Val
  | .sLd rd base off =>
      { s with regs := setReg s.regs rd (ld s.mem (base + off)) }
  | .sOp rd ra rb =>
      { s with regs := setReg s.regs rd (fop (s.regs ra) (s.regs rb)) }
  | .sSt base off rs =>
      { s with mem := st s.mem (base + off) (s.regs rs) }
  | .vLd4 vd base =>
      { s with v4 := setReg s.v4 vd (vld4 s.mem base) }
  | .vOp4 vd va vb =>
      { s with v4 := setReg s.v4 vd (vop4 fop (s.v4 va) (s.v4 vb)) }
  | .vSt4 base vs =>
      { s with mem := vst4 s.mem base (s.v4 vs) }
  | .vLd2 vd base =>
      { s with v2 := setReg s.v2 vd (vmovupdLd2 s.mem base) }
  | .vBcast2 vd rs =>
      { s with v2 := setReg s.v2 vd (vmovddup (s.regs rs)) }
  | .vOp2 vd va vb =>
      { s with v2 := setReg s.v2 vd (voppd fop (s.v2 va) (s.v2 vb)) }
  | .vSt2 base vs =>
      { s with mem := vmovupdSt2 s.mem base (s.v2 vs) }

/-- Straight-line basic-block execution. -/
def execProg {Val : Type} (fop : Val → Val → Val) :
    SlpState Val → List SlpInst → SlpState Val
  | s, [] => s
  | s, i :: rest => execProg fop (execInst fop s i) rest

/-- Predicate characterizing pure non-store instructions (loads, broadcasts, arithmetic). -/
def isStoreInst : SlpInst → Bool
  | .sSt _ _ _ => true
  | .vSt4 _ _  => true
  | .vSt2 _ _  => true
  | _          => false

/-- A straight-line instruction prefix that performs no heap stores leaves `mem` unchanged. -/
theorem execProg_mem_unchanged_of_no_stores {Val : Type} (fop : Val → Val → Val) :
    ∀ (p : List SlpInst) (s : SlpState Val),
      (∀ i ∈ p, isStoreInst i = false) →
      (execProg fop s p).mem = s.mem
  | [], _, _ => rfl
  | i :: rest, s, hns => by
      have hi : isStoreInst i = false := hns i (List.mem_cons_self ..)
      have hrest : ∀ j ∈ rest, isStoreInst j = false :=
        fun j hj => hns j (List.mem_cons_of_mem i hj)
      have hstep : (execInst fop s i).mem = s.mem := by
        cases i <;> simp [isStoreInst] at hi <;> rfl
      rw [execProg, execProg_mem_unchanged_of_no_stores fop rest (execInst fop s i) hrest, hstep]

/-- info: 'ZedVerify.SlpArrUniqSound.execProg_mem_unchanged_of_no_stores' depends on axioms: [propext] -/
#guard_msgs in #print axioms ZedVerify.SlpArrUniqSound.execProg_mem_unchanged_of_no_stores

/-- Reading from a distinct byte address bypasses a scalar store. -/
private theorem ld_st_ne {Val : Type} (m : Mem Val) {a b : Nat} (v : Val) (hne : a ≠ b) :
    ld (st m b v) a = ld m a := by
  simp [ld, st, hne]

/-- Program concatenation distributes over `execProg`. -/
private theorem execProg_append {Val : Type} (fop : Val → Val → Val) :
    ∀ (p q : List SlpInst) (s : SlpState Val),
      execProg fop s (p ++ q) = execProg fop (execProg fop s p) q
  | [], _, _ => rfl
  | i :: rest, q, s => execProg_append fop rest q (execInst fop s i)

/-- 4-lane loads-before-stores scalar program (lane-grouped loads & ops precede all 4 stores). -/
def scalar4LoadsBeforeStoresProg (dst lhs rhs : Nat) : List SlpInst :=
  [ .sLd 0 lhs 0,  .sLd 1 rhs 0,  .sOp 8  0 1
  , .sLd 2 lhs 8,  .sLd 3 rhs 8,  .sOp 9  2 3
  , .sLd 4 lhs 16, .sLd 5 rhs 16, .sOp 10 4 5
  , .sLd 6 lhs 24, .sLd 7 rhs 24, .sOp 11 6 7
  , .sSt dst 0 8,  .sSt dst 8 9,  .sSt dst 16 10, .sSt dst 24 11 ]

/-- 4-lane all-loads-hoisted scalar program (all 8 loads precede all 4 ops and all 4 stores). -/
def scalar4AllLoadsFirstProg (dst lhs rhs : Nat) : List SlpInst :=
  [ .sLd 0 lhs 0,  .sLd 1 lhs 8,  .sLd 2 lhs 16, .sLd 3 lhs 24
  , .sLd 4 rhs 0,  .sLd 5 rhs 8,  .sLd 6 rhs 16, .sLd 7 rhs 24
  , .sOp 8  0 4,   .sOp 9  1 5,   .sOp 10 2 6,   .sOp 11 3 7
  , .sSt dst 0 8,  .sSt dst 8 9,  .sSt dst 16 10, .sSt dst 24 11 ]

/-- 4-lane interleaved scalar program (`ld lhs[k]; ld rhs[k]; op; st dst[k]` for `k = 0..3`). -/
def scalar4InterleavedProg (dst lhs rhs : Nat) : List SlpInst :=
  [ .sLd 0 lhs 0,  .sLd 1 rhs 0,  .sOp 2 0 1, .sSt dst 0  2
  , .sLd 0 lhs 8,  .sLd 1 rhs 8,  .sOp 2 0 1, .sSt dst 8  2
  , .sLd 0 lhs 16, .sLd 1 rhs 16, .sOp 2 0 1, .sSt dst 16 2
  , .sLd 0 lhs 24, .sLd 1 rhs 24, .sOp 2 0 1, .sSt dst 24 2 ]

/-- 4-wide SLP bundle program (`vld4 lhs; vld4 rhs; vop4; vst4 dst`). -/
def slp4BundleProg (dst lhs rhs : Nat) : List SlpInst :=
  [ .vLd4 0 lhs, .vLd4 1 rhs, .vOp4 2 0 1, .vSt4 dst 2 ]

/-- Byte-range disjointness: `[a, a + width)` and `[b, b + width)` share no byte address. -/
def rangeDisjoint (a b width : Nat) : Prop :=
  a + width ≤ b ∨ b + width ≤ a

/-- Fail-closed aliasing guard for 4-wide interleaved SLP:
    each source (`lhs`, `rhs`) is either byte-disjoint on `[base, base + 32)` from `dst`,
    or identical to `dst` (in-place lane-aligned update at offsets `0, 8, 16, 24`). -/
def slp4SafeAlias (dst lhs rhs : Nat) : Prop :=
  (rangeDisjoint dst lhs 32 ∨ dst = lhs) ∧
  (rangeDisjoint dst rhs 32 ∨ dst = rhs)

/-- Under `rangeDisjoint dst src 32 ∨ dst = src`, no earlier lane store `dst + 8*j`
    can alias any strictly later lane load `src + 8*k` (`j < k < 4`). -/
private theorem safe_alias_later_lane_ne {dst src : Nat} (j k : Nat)
    (h : rangeDisjoint dst src 32 ∨ dst = src) (hj : j < k) (hk : k < 4) :
    src + 8 * k ≠ dst + 8 * j := by
  rcases h with (hdisj | heq)
  · rcases hdisj with h1 | h2 <;> omega
  · omega

/-- Theorem 1 (`slp_4wide_loads_before_stores_sound`):
    Whenever ALL loads precede ALL stores — even when `dst`, `lhs`, and `rhs` arbitrarily alias
    (e.g., `dst = lhs + 8` or `dst = rhs + 16`) — 4-wide SLP bundle execution (`vld4; vld4; vop4; vst4`)
    produces the EXACT same heap as 4-lane scalar execution (both lane-grouped loads-before-stores
    and all-loads-first schedules), preserves every non-target address, and computes the exact
    per-lane `fop` result for any abstract carrier `Val` and arbitrary binary op `fop`. -/
theorem slp_4wide_loads_before_stores_sound {Val : Type} (fop : Val → Val → Val)
    (st0 : SlpState Val) (dst lhs rhs : Nat) :
    let slpMem     := (execProg fop st0 (slp4BundleProg dst lhs rhs)).mem
    let groupedMem := (execProg fop st0 (scalar4LoadsBeforeStoresProg dst lhs rhs)).mem
    let hoistedMem := (execProg fop st0 (scalar4AllLoadsFirstProg dst lhs rhs)).mem
    slpMem = groupedMem ∧
    slpMem = hoistedMem ∧
    slpMem (dst + 0)  = fop (st0.mem (lhs + 0))  (st0.mem (rhs + 0))  ∧
    slpMem (dst + 8)  = fop (st0.mem (lhs + 8))  (st0.mem (rhs + 8))  ∧
    slpMem (dst + 16) = fop (st0.mem (lhs + 16)) (st0.mem (rhs + 16)) ∧
    slpMem (dst + 24) = fop (st0.mem (lhs + 24)) (st0.mem (rhs + 24)) ∧
    (∀ a, a ≠ dst + 0 → a ≠ dst + 8 → a ≠ dst + 16 → a ≠ dst + 24 → slpMem a = st0.mem a) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [slp4BundleProg, scalar4LoadsBeforeStoresProg, execProg, execInst,
      setReg, vld4, vop4, vst4, ld]
  · simp [slp4BundleProg, scalar4AllLoadsFirstProg, execProg, execInst,
      setReg, vld4, vop4, vst4, ld]
  · simp [slp4BundleProg, execProg, execInst, setReg, vld4, vop4, vst4, ld, st]
  · simp [slp4BundleProg, execProg, execInst, setReg, vld4, vop4, vst4, ld, st]
  · simp [slp4BundleProg, execProg, execInst, setReg, vld4, vop4, vst4, ld, st]
  · simp [slp4BundleProg, execProg, execInst, setReg, vld4, vop4, vst4, ld, st]
  · intro a h0 h8 h16 h24
    have h0' : a ≠ dst := by simpa using h0
    simp [slp4BundleProg, execProg, execInst, setReg, vld4, vop4, vst4, st, h0', h8, h16, h24]

/--
info: 'ZedVerify.SlpArrUniqSound.slp_4wide_loads_before_stores_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms ZedVerify.SlpArrUniqSound.slp_4wide_loads_before_stores_sound

/-- Theorem 1b (`slp_4wide_any_nostore_prefix_sound`):
    Generalizes loads-before-stores to ANY arbitrary store-free straight-line prefix `prefixProg`
    that computes the 4 lane results into arbitrary registers `r0, r1, r2, r3` before the 4 scalar
    stores (`dst + 0, dst + 8, dst + 16, dst + 24`): even with arbitrary aliasing among `dst`,
    `lhs`, and `rhs`, 4-wide SLP produces the EXACT same heap. -/
theorem slp_4wide_any_nostore_prefix_sound {Val : Type} (fop : Val → Val → Val)
    (st0 : SlpState Val) (dst lhs rhs r0 r1 r2 r3 : Nat) (prefixProg : List SlpInst)
    (hns : ∀ i ∈ prefixProg, isStoreInst i = false)
    (hr0 : (execProg fop st0 prefixProg).regs r0 = fop (st0.mem (lhs + 0))  (st0.mem (rhs + 0)))
    (hr1 : (execProg fop st0 prefixProg).regs r1 = fop (st0.mem (lhs + 8))  (st0.mem (rhs + 8)))
    (hr2 : (execProg fop st0 prefixProg).regs r2 = fop (st0.mem (lhs + 16)) (st0.mem (rhs + 16)))
    (hr3 : (execProg fop st0 prefixProg).regs r3 = fop (st0.mem (lhs + 24)) (st0.mem (rhs + 24))) :
    (execProg fop st0 (slp4BundleProg dst lhs rhs)).mem =
    (execProg fop st0 (prefixProg ++ [.sSt dst 0 r0, .sSt dst 8 r1, .sSt dst 16 r2, .sSt dst 24 r3])).mem := by
  have hmem := execProg_mem_unchanged_of_no_stores fop prefixProg st0 hns
  rw [execProg_append]
  simp only [slp4BundleProg, execProg, execInst, setReg, vld4, vop4, vst4, ld,
    show (0 : Nat) ≠ 1 by decide, ↓reduceIte, hmem, hr0, hr1, hr2, hr3]

/-- info: 'ZedVerify.SlpArrUniqSound.slp_4wide_any_nostore_prefix_sound' depends on axioms: [propext] -/
#guard_msgs in #print axioms ZedVerify.SlpArrUniqSound.slp_4wide_any_nostore_prefix_sound

/-- Theorem 2 (`slp_4wide_disjoint_bases_sound`):
    Whenever `dst` range `[dst, dst + 32)` is disjoint from `lhs` and `rhs` ranges
    (or `dst = lhs` / `dst = rhs` with identical 8-byte aligned offsets `0, 8, 16, 24`),
    interleaved 4-lane scalar execution produces the EXACT same heap as 4-wide SLP bundle execution. -/
theorem slp_4wide_disjoint_bases_sound {Val : Type} (fop : Val → Val → Val)
    (st0 : SlpState Val) (dst lhs rhs : Nat)
    (halias : slp4SafeAlias dst lhs rhs) :
    (execProg fop st0 (slp4BundleProg dst lhs rhs)).mem =
    (execProg fop st0 (scalar4InterleavedProg dst lhs rhs)).mem := by
  have hl10 : lhs + 8  ≠ dst + 0  := safe_alias_later_lane_ne 0 1 halias.1 (by omega) (by omega)
  have hl20 : lhs + 16 ≠ dst + 0  := safe_alias_later_lane_ne 0 2 halias.1 (by omega) (by omega)
  have hl21 : lhs + 16 ≠ dst + 8  := safe_alias_later_lane_ne 1 2 halias.1 (by omega) (by omega)
  have hl30 : lhs + 24 ≠ dst + 0  := safe_alias_later_lane_ne 0 3 halias.1 (by omega) (by omega)
  have hl31 : lhs + 24 ≠ dst + 8  := safe_alias_later_lane_ne 1 3 halias.1 (by omega) (by omega)
  have hl32 : lhs + 24 ≠ dst + 16 := safe_alias_later_lane_ne 2 3 halias.1 (by omega) (by omega)
  have hr10 : rhs + 8  ≠ dst + 0  := safe_alias_later_lane_ne 0 1 halias.2 (by omega) (by omega)
  have hr20 : rhs + 16 ≠ dst + 0  := safe_alias_later_lane_ne 0 2 halias.2 (by omega) (by omega)
  have hr21 : rhs + 16 ≠ dst + 8  := safe_alias_later_lane_ne 1 2 halias.2 (by omega) (by omega)
  have hr30 : rhs + 24 ≠ dst + 0  := safe_alias_later_lane_ne 0 3 halias.2 (by omega) (by omega)
  have hr31 : rhs + 24 ≠ dst + 8  := safe_alias_later_lane_ne 1 3 halias.2 (by omega) (by omega)
  have hr32 : rhs + 24 ≠ dst + 16 := safe_alias_later_lane_ne 2 3 halias.2 (by omega) (by omega)
  simp only [slp4BundleProg, scalar4InterleavedProg, execProg, execInst,
    setReg, vld4, vop4, vst4]
  simp only [show (0 : Nat) ≠ 1 by decide, ↓reduceIte]
  simp only [ld_st_ne _ _ hl10, ld_st_ne _ _ hl21, ld_st_ne _ _ hl20,
    ld_st_ne _ _ hl32, ld_st_ne _ _ hl31, ld_st_ne _ _ hl30,
    ld_st_ne _ _ hr10, ld_st_ne _ _ hr21, ld_st_ne _ _ hr20,
    ld_st_ne _ _ hr32, ld_st_ne _ _ hr31, ld_st_ne _ _ hr30]

/-- info: 'ZedVerify.SlpArrUniqSound.slp_4wide_disjoint_bases_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.SlpArrUniqSound.slp_4wide_disjoint_bases_sound

/-- 2-wide scalar-broadcast loads-hoisted program (`out[k] = a[k] op s`, `k = 0, 1`),
    with broadcast scalar held in register `rs` (temps `rs+1..rs+4` never clobber `rs`). -/
def scalar2BroadcastLoadsHoistedProg (dst a rs : Nat) : List SlpInst :=
  [ .sLd (rs + 1) a 0, .sOp (rs + 3) (rs + 1) rs
  , .sLd (rs + 2) a 8, .sOp (rs + 4) (rs + 2) rs
  , .sSt dst 0 (rs + 3), .sSt dst 8 (rs + 4) ]

/-- 2-wide scalar-broadcast interleaved program (`ld a[k]; op s; st dst[k]` for `k = 0, 1`). -/
def scalar2BroadcastInterleavedProg (dst a rs : Nat) : List SlpInst :=
  [ .sLd (rs + 1) a 0, .sOp (rs + 3) (rs + 1) rs, .sSt dst 0 (rs + 3)
  , .sLd (rs + 2) a 8, .sOp (rs + 4) (rs + 2) rs, .sSt dst 8 (rs + 4) ]

/-- 2-wide SIMD scalar-broadcast program: `vmovupd` + `vmovddup` + `voppd` + `vmovupd`. -/
def slp2BroadcastProg (dst a rs : Nat) : List SlpInst :=
  [ .vLd2 0 a, .vBcast2 1 rs, .vOp2 2 0 1, .vSt2 dst 2 ]

/-- Theorem 3 (`slp_2wide_broadcast_sound`):
    2-wide scalar-broadcast (`out[k] = a[k] op s`, `k = 0, 1`) is bit-identical to
    `vmovupd` + `vmovddup` + `voppd` + `vmovupd`:
    1. Unconditionally identical to loads-hoisted 2-wide scalar execution (arbitrary aliasing);
    2. Identical to interleaved 2-wide scalar execution whenever `[dst, dst+16)` is disjoint
       from `[a, a+16)` or `dst = a`;
    3. Exact lane 0 (`dst + 0`) and lane 1 (`dst + 8`) post-state values. -/
theorem slp_2wide_broadcast_sound {Val : Type} (fop : Val → Val → Val)
    (st0 : SlpState Val) (dst a rs : Nat) :
    let slpMem     := (execProg fop st0 (slp2BroadcastProg dst a rs)).mem
    let hoistedMem := (execProg fop st0 (scalar2BroadcastLoadsHoistedProg dst a rs)).mem
    slpMem = hoistedMem ∧
    ((rangeDisjoint dst a 16 ∨ dst = a) →
      slpMem = (execProg fop st0 (scalar2BroadcastInterleavedProg dst a rs)).mem) ∧
    slpMem (dst + 0) = fop (st0.mem (a + 0)) (st0.regs rs) ∧
    slpMem (dst + 8) = fop (st0.mem (a + 8)) (st0.regs rs) := by
  have h1 : rs ≠ rs + 1 := by omega
  have h2 : rs ≠ rs + 2 := by omega
  have h3 : rs ≠ rs + 3 := by omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [slp2BroadcastProg, scalar2BroadcastLoadsHoistedProg, execProg, execInst,
      setReg, vmovupdLd2, vmovddup, voppd, vmovupdSt2, ld]
  · intro halias
    have ha10 : a + 8 ≠ dst + 0 := by
      rcases halias with (hdisj | heq)
      · rcases hdisj with hd1 | hd2 <;> omega
      · omega
    simp only [slp2BroadcastProg, scalar2BroadcastInterleavedProg, execProg, execInst,
      setReg, vmovupdLd2, vmovddup, voppd, vmovupdSt2,
      show (0 : Nat) ≠ 1 by decide,
      h1, h2, h3, ↓reduceIte, ld_st_ne _ _ ha10]
  · simp [slp2BroadcastProg, execProg, execInst, setReg, vmovupdLd2, vmovddup, voppd,
      vmovupdSt2, ld, st]
  · simp [slp2BroadcastProg, execProg, execInst, setReg, vmovupdLd2, vmovddup, voppd,
      vmovupdSt2, ld, st]

/-- info: 'ZedVerify.SlpArrUniqSound.slp_2wide_broadcast_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.SlpArrUniqSound.slp_2wide_broadcast_sound

/-- Concrete initial state for Negative Control 1 (`dst = lhs + 8`, distinct base pointers). -/
def negSlpInitMem : Mem Nat
  | 100 => 10
  | 108 => 20
  | 116 => 30
  | 124 => 40
  | 200 => 1
  | 208 => 1
  | 216 => 1
  | 224 => 1
  | _   => 0

/-- Concrete initial `SlpState` for Negative Control 1. -/
def negSlpInitState : SlpState Nat :=
  { mem  := negSlpInitMem
    regs := fun _ => 0
    v2   := fun _ => { l0 := 0, l1 := 0 }
    v4   := fun _ => { l0 := 0, l1 := 0, l2 := 0, l3 := 0 } }

/-- Negative Control 1 (`neg_slp_interleaved_cross_base_alias_unsound`):
    Explicit counterexample with distinct base pointers `p_out = p_a + 8` (`108 ≠ 100`) and
    disjoint `p_b = 200`:
    - Interleaved scalar `st(p_out, 0)` writes `11` to address `108` (`p_a + 8`), so lane 1's
      `ld(p_a, 8)` reads the newly written `11` and stores `12` at `p_out + 8` (`116`).
    - 4-wide SLP `vld4(p_a)` reads the old value `20` from address `108` and stores `21` at `116`.
    - `12 ≠ 21`, so the heaps diverge! Proves our fail-closed cross-base aliasing guard
      (`slp4SafeAlias`) is strictly required for interleaved SLP vectorization. -/
theorem neg_slp_interleaved_cross_base_alias_unsound :
    let lhsBase : Nat := 100
    let dstBase : Nat := lhsBase + 8
    let rhsBase : Nat := 200
    let scalarMem := (execProg (· + ·) negSlpInitState (scalar4InterleavedProg dstBase lhsBase rhsBase)).mem
    let slpMem    := (execProg (· + ·) negSlpInitState (slp4BundleProg dstBase lhsBase rhsBase)).mem
    dstBase ≠ lhsBase ∧
    ¬ slp4SafeAlias dstBase lhsBase rhsBase ∧
    scalarMem (dstBase + 8) = 12 ∧
    slpMem    (dstBase + 8) = 21 ∧
    scalarMem ≠ slpMem := by
  refine ⟨by decide, ?_, by decide, by decide, ?_⟩
  · intro h
    rcases h.1 with (hdisj | heq)
    · rcases hdisj with h1 | h2 <;> omega
    · omega
  · intro heq
    have hval : (execProg (· + ·) negSlpInitState (scalar4InterleavedProg 108 100 200)).mem 116 =
                (execProg (· + ·) negSlpInitState (slp4BundleProg 108 100 200)).mem 116 :=
      congrFun heq 116
    have hs : (execProg (· + ·) negSlpInitState (scalar4InterleavedProg 108 100 200)).mem 116 = 12 := by
      decide
    have hv : (execProg (· + ·) negSlpInitState (slp4BundleProg 108 100 200)).mem 116 = 21 := by
      decide
    omega

/-- info: 'ZedVerify.SlpArrUniqSound.neg_slp_interleaved_cross_base_alias_unsound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.SlpArrUniqSound.neg_slp_interleaved_cross_base_alias_unsound


/-!
===============================================================================
Part 2 — Beyond-Perceus Loop-Carried Flat-Array Uniqueness Hoisting Soundness
         (modeling `zed/selfhost/stage1_driver/ir_opt_arr_uniq.zed`)
===============================================================================
-/

/-- Logical flat-array object view in the Perceus heap. -/
structure ArrObj where
  rc   : Nat
  flat : Bool
  len  : Nat
  data : Array Int
  deriving DecidableEq, Repr

/-- Physical array header stored at heap pointer `arr` (modeling `OFF = {#rc -> -16,
    #meta -> -8, #len -> 0, #data -> 16}` in `ir_opt_arr_uniq.zed`). -/
structure ArrHdr where
  rc      : Nat
  flat    : Bool
  len     : Nat
  dataPtr : Nat
  deriving DecidableEq, Repr

/-- Status tag returned by `s1_arr_set_checked_rc` (`ok` vs `#outOfBounds`). -/
inductive SetTag where
  | ok
  | outOfBounds
  deriving DecidableEq, Repr

/-- Perceus heap separating array headers (`hdrs`, pointer `0` = null) from flat backing
    element buffers (`bufs`, indexed by `dataPtr`). -/
structure PerceusHeap where
  hdrs    : Nat → Option ArrHdr
  bufs    : Nat → Option (Array Int)
  nextPtr : Nat
  nextBuf : Nat

/-- Outcome of a single checked array-set operation. -/
structure SetResult where
  heap : PerceusHeap
  tag  : SetTag
  ptr  : Nat

/-- Read the logical `ArrObj` view at heap pointer `p`. -/
def readArrObj (h : PerceusHeap) (p : Nat) : Option ArrObj :=
  match h.hdrs p with
  | none => none
  | some hdr =>
      match h.bufs hdr.dataPtr with
      | none => none
      | some d => some { rc := hdr.rc, flat := hdr.flat, len := hdr.len, data := d }

/-- In-place mutation of flat backing buffer `dataPtr` at index `idx` to `val`.
    Leaves all headers (`hdrs`), `nextPtr`, `nextBuf`, and all other buffers untouched. -/
def writeBufInPlace (h : PerceusHeap) (dataPtr idx : Nat) (val : Int) : PerceusHeap :=
  { h with
    bufs := fun d =>
      if d = dataPtr then
        (h.bufs d).map (fun arr => arr.setIfInBounds idx val)
      else
        h.bufs d }

/-- Decrement reference count of array header `p` by 1 (if present). -/
def dropRef (h : PerceusHeap) (p : Nat) : PerceusHeap :=
  { h with
    hdrs := fun k =>
      if k = p then
        (h.hdrs k).map (fun hdr => { hdr with rc := hdr.rc - 1 })
      else
        h.hdrs k }

/-- Allocate a fresh array header + backing data buffer with `rc = 1`. -/
def allocArr (h : PerceusHeap) (flat : Bool) (len : Nat) (data : Array Int) :
    PerceusHeap × Nat :=
  let p := h.nextPtr
  let d := h.nextBuf
  let hdr : ArrHdr := { rc := 1, flat := flat, len := len, dataPtr := d }
  let h' : PerceusHeap := {
    hdrs    := fun k => if k = p then some hdr else h.hdrs k
    bufs    := fun b => if b = d then some data else h.bufs b
    nextPtr := p + 1
    nextBuf := d + 1
  }
  (h', p)

/-- Allocate a fresh empty flat array `[]` (`rc = 1, flat = true, len = 0, data = #[]`). -/
def allocEmptyArr (h : PerceusHeap) : PerceusHeap × Nat :=
  allocArr h true 0 #[]

/-- Reference semantics of `s1_arr_set_checked_rc` with `#outOfBounds -> emptyArr` recovery
    (`a' = a.set(idx, val) else #outOfBounds -> []`):
    - Null pointer (`arr = 0`), missing header, or `idx ≥ len`: drops `arr`, allocates fresh
      `emptyArr`, returns `tag = .outOfBounds`.
    - Non-null, `flat = true`, `rc = 1`, and `idx < len`: mutates backing buffer `hdr.dataPtr`
      in-place, preserves header and exact pointer `arr`, returns `tag = .ok`.
    - Non-null, `idx < len`, and (`rc ≠ 1` or `flat = false`): CoW-clones into a fresh
      unique allocation (`rc = 1`) with element `idx` set to `val`, drops `arr` (leaving any
      shared observer snapshot completely intact), returns `tag = .ok`. -/
def s1_arr_set_checked_rc (h : PerceusHeap) (arr idx : Nat) (val : Int) : SetResult :=
  if arr = 0 then
    let (h', emp) := allocEmptyArr h
    { heap := h', tag := .outOfBounds, ptr := emp }
  else
    match h.hdrs arr with
    | none =>
        let (h', emp) := allocEmptyArr h
        { heap := h', tag := .outOfBounds, ptr := emp }
    | some hdr =>
        if idx < hdr.len then
          if hdr.flat && hdr.rc == 1 then
            { heap := writeBufInPlace h hdr.dataPtr idx val, tag := .ok, ptr := arr }
          else
            let oldData := (h.bufs hdr.dataPtr).getD #[]
            let newData := oldData.setIfInBounds idx val
            let hDrop := dropRef h arr
            let (h', newPtr) := allocArr hDrop hdr.flat hdr.len newData
            { heap := h', tag := .ok, ptr := newPtr }
        else
          let hDrop := dropRef h arr
          let (h', emp) := allocEmptyArr hDrop
          { heap := h', tag := .outOfBounds, ptr := emp }

/-- Theorem 4 (`arr_uniq_in_place_preserves_hdr`):
    When `arr` is non-null, `flat == true`, `rc == 1`, and `idx < len`,
    `s1_arr_set_checked_rc` mutates the backing buffer `hdr.dataPtr` in-place,
    returns the EXACT same pointer `arr` and `.ok` tag, performs zero allocations,
    and preserves the header (`rc == 1`, `flat == true`, `len`, and `dataPtr`) verbatim! -/
theorem arr_uniq_in_place_preserves_hdr (h : PerceusHeap) (arr idx : Nat) (val : Int)
    (hdr : ArrHdr)
    (hnz   : arr ≠ 0)
    (hhdr  : h.hdrs arr = some hdr)
    (hflat : hdr.flat = true)
    (hrc   : hdr.rc = 1)
    (hbnd  : idx < hdr.len) :
    let res := s1_arr_set_checked_rc h arr idx val
    res.ptr = arr ∧
    res.tag = .ok ∧
    res.heap = writeBufInPlace h hdr.dataPtr idx val ∧
    res.heap.hdrs arr = some hdr ∧
    hdr.rc = 1 ∧
    hdr.flat = true ∧
    res.heap.nextPtr = h.nextPtr ∧
    res.heap.nextBuf = h.nextBuf ∧
    (∀ d, h.bufs hdr.dataPtr = some d →
      readArrObj res.heap arr =
        some { rc := 1, flat := true, len := hdr.len, data := d.setIfInBounds idx val }) := by
  have hstep : s1_arr_set_checked_rc h arr idx val =
      { heap := writeBufInPlace h hdr.dataPtr idx val, tag := .ok, ptr := arr } := by
    simp [s1_arr_set_checked_rc, hnz, hhdr, hbnd, hflat, hrc]
  refine ⟨?_, ?_, ?_, ?_, hrc, hflat, ?_, ?_, ?_⟩
  · simp [hstep]
  · simp [hstep]
  · simp [hstep]
  · simp [hstep, writeBufInPlace, hhdr]
  · simp [hstep, writeBufInPlace]
  · simp [hstep, writeBufInPlace]
  · intro d hd
    simp [hstep, readArrObj, writeBufInPlace, hhdr, hd, hrc, hflat]

/-- info: 'ZedVerify.SlpArrUniqSound.arr_uniq_in_place_preserves_hdr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.SlpArrUniqSound.arr_uniq_in_place_preserves_hdr

/-- Hoisted preheader state computed once before entering the loop (`emit_pre`). -/
structure HoistPre where
  uniq0          : Bool
  hoistedLen     : Nat
  hoistedDataPtr : Nat
  deriving DecidableEq, Repr

/-- Preheader check hoisted out of the loop:
    evaluates `arr != 0 && flat == true && rc == 1` and hoists `(len, dataPtr)` loads. -/
def hoistPreheader (h : PerceusHeap) (arr : Nat) : HoistPre :=
  if arr = 0 then
    { uniq0 := false, hoistedLen := 0, hoistedDataPtr := 0 }
  else
    match h.hdrs arr with
    | none => { uniq0 := false, hoistedLen := 0, hoistedDataPtr := 0 }
    | some hdr =>
        if hdr.flat && hdr.rc == 1 then
          { uniq0 := true, hoistedLen := hdr.len, hoistedDataPtr := hdr.dataPtr }
        else
          { uniq0 := false, hoistedLen := 0, hoistedDataPtr := 0 }

/-- Loop-carried state of the hoisted loop (including the 1-bit `uniqBp` PHI). -/
structure HoistStepResult where
  heap   : PerceusHeap
  tag    : SetTag
  ptr    : Nat
  uniqBp : Bool

/-- Single iteration of the hoisted loop:
    - Fast path (`uniqBp = true ∧ idx < pre.hoistedLen`): stores directly through hoisted
      `pre.hoistedDataPtr` (zero header loads, zero RC checks), preserving `ptr` and `uniqBp = true`.
    - Slow/OOB fallback (`uniqBp = false ∨ idx ≥ pre.hoistedLen`): invokes `s1_arr_set_checked_rc`
      and flips `uniqBp` to `false` across the merge and backedge! -/
def stepHoisted (pre : HoistPre) (h : PerceusHeap) (arr : Nat) (uniqBp : Bool)
    (idx : Nat) (val : Int) : HoistStepResult :=
  if uniqBp && decide (idx < pre.hoistedLen) then
    { heap   := writeBufInPlace h pre.hoistedDataPtr idx val
      tag    := .ok
      ptr    := arr
      uniqBp := true }
  else
    let r := s1_arr_set_checked_rc h arr idx val
    { heap := r.heap, tag := r.tag, ptr := r.ptr, uniqBp := false }

/-- Reference counted loop executing `n` iterations (`k, k+1, ..., k+n-1`) via `s1_arr_set_checked_rc`. -/
def runRefLoop (idxStream : Nat → Nat) (valStream : Nat → Int) :
    Nat → Nat → PerceusHeap → SetTag → Nat → SetResult
  | 0, _, h, tag, arr => { heap := h, tag := tag, ptr := arr }
  | n + 1, k, h, _, arr =>
      let r := s1_arr_set_checked_rc h arr (idxStream k) (valStream k)
      runRefLoop idxStream valStream n (k + 1) r.heap r.tag r.ptr

/-- Hoisted loop body executing `n` iterations carrying the 1-bit `uniqBp` PHI. -/
def runHoistLoopBody (pre : HoistPre) (idxStream : Nat → Nat) (valStream : Nat → Int) :
    Nat → Nat → PerceusHeap → SetTag → Nat → Bool → HoistStepResult
  | 0, _, h, tag, arr, uniqBp =>
      { heap := h, tag := tag, ptr := arr, uniqBp := uniqBp }
  | n + 1, k, h, _, arr, uniqBp =>
      let r := stepHoisted pre h arr uniqBp (idxStream k) (valStream k)
      runHoistLoopBody pre idxStream valStream n (k + 1) r.heap r.tag r.ptr r.uniqBp

/-- Complete hoisted counted loop: preheader check + `n`-trip hoisted loop body. -/
def runHoistLoop (idxStream : Nat → Nat) (valStream : Nat → Int)
    (n : Nat) (h0 : PerceusHeap) (arr0 : Nat) : HoistStepResult :=
  let pre := hoistPreheader h0 arr0
  runHoistLoopBody pre idxStream valStream n 0 h0 .ok arr0 pre.uniq0

/-- Loop invariant linking the 1-bit `uniqBp` PHI to the live Perceus heap header of `arr`. -/
def HoistInv (pre : HoistPre) (h : PerceusHeap) (arr : Nat) (uniqBp : Bool) : Prop :=
  uniqBp = true →
    arr ≠ 0 ∧
    ∃ hdr, h.hdrs arr = some hdr ∧
      hdr.flat = true ∧
      hdr.rc = 1 ∧
      hdr.len = pre.hoistedLen ∧
      hdr.dataPtr = pre.hoistedDataPtr

/-- Preheader establishes `HoistInv` for any initial heap `h0` and pointer `arr0`. -/
private theorem hoistPreheader_establishes_inv (h0 : PerceusHeap) (arr0 : Nat) :
    HoistInv (hoistPreheader h0 arr0) h0 arr0 (hoistPreheader h0 arr0).uniq0 := by
  intro hu
  unfold hoistPreheader at hu ⊢
  split at hu
  · simp at hu
  · rename_i hnz
    cases hhdr : h0.hdrs arr0 with
    | none => simp [hhdr] at hu
    | some hdr =>
        simp [hhdr] at hu
        split at hu
        · rename_i hcond
          refine ⟨hnz, hdr, rfl, hcond.1, hcond.2, ?_, ?_⟩ <;> simp [hnz, hcond.1, hcond.2]
        · simp at hu

/-- Single-step lockstep simulation & invariant preservation for `stepHoisted` vs `s1_arr_set_checked_rc`. -/
private theorem stepHoisted_lockstep (pre : HoistPre) (h : PerceusHeap) (arr : Nat)
    (uniqBp : Bool) (idx : Nat) (val : Int)
    (hinv : HoistInv pre h arr uniqBp) :
    let hs := stepHoisted pre h arr uniqBp idx val
    let rs := s1_arr_set_checked_rc h arr idx val
    hs.heap = rs.heap ∧
    hs.tag  = rs.tag ∧
    hs.ptr  = rs.ptr ∧
    HoistInv pre hs.heap hs.ptr hs.uniqBp := by
  by_cases hfast : uniqBp = true ∧ idx < pre.hoistedLen
  · rcases hfast with ⟨hu, hidx⟩
    rcases hinv hu with ⟨hnz, hdr, hhdr, hflat, hrc, hlen, hdp⟩
    have hbnd : idx < hdr.len := hlen.symm ▸ hidx
    have hpres := arr_uniq_in_place_preserves_hdr h arr idx val hdr hnz hhdr hflat hrc hbnd
    have hcond : (uniqBp && decide (idx < pre.hoistedLen)) = true := by
      simp [hu, hidx]
    simp only [stepHoisted, hcond, ↓reduceIte]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hpres.2.2.1, hdp]
    · exact hpres.2.1.symm
    · exact hpres.1.symm
    · intro _
      refine ⟨hnz, hdr, ?_, hflat, hrc, hlen, hdp⟩
      simp [writeBufInPlace, hhdr]
  · have hcond : (uniqBp && decide (idx < pre.hoistedLen)) = false := by
      cases uniqBp
      · rfl
      · have hge : ¬ idx < pre.hoistedLen := fun hlt => hfast ⟨rfl, hlt⟩
        simp [hge]
    simp only [stepHoisted, hcond, Bool.false_eq_true, ↓reduceIte]
    refine ⟨trivial, trivial, trivial, ?_⟩
    intro hfalse
    cases hfalse

/-- Multi-iteration lockstep induction for `runHoistLoopBody` vs `runRefLoop`. -/
private theorem runHoistLoopBody_lockstep (pre : HoistPre)
    (idxStream : Nat → Nat) (valStream : Nat → Int) :
    ∀ (n k : Nat) (h : PerceusHeap) (tag : SetTag) (arr : Nat) (uniqBp : Bool),
      HoistInv pre h arr uniqBp →
      let hr := runHoistLoopBody pre idxStream valStream n k h tag arr uniqBp
      let rr := runRefLoop idxStream valStream n k h tag arr
      hr.heap = rr.heap ∧ hr.tag = rr.tag ∧ hr.ptr = rr.ptr
  | 0, _, _, _, _, _, _ => ⟨rfl, rfl, rfl⟩
  | n + 1, k, h, _, arr, uniqBp, hinv => by
      have hstep := stepHoisted_lockstep pre h arr uniqBp (idxStream k) (valStream k) hinv
      rcases hstep with ⟨hh, ht, hp, hinv'⟩
      dsimp only [runHoistLoopBody, runRefLoop]
      rw [hh, ht, hp]
      exact runHoistLoopBody_lockstep pre idxStream valStream n (k + 1) _ _ _ _ (by
        rw [← hh, ← hp]
        exact hinv')

/-- Theorem 5 (`arr_uniq_hoist_loop_sound`):
    Hoisting the `(arr != 0 && flat && rc == 1)` uniqueness check and `(len, dataPtr)` loads
    to the loop preheader, and carrying the 1-bit `uniqBp` PHI that resets to `false` on any
    slow-path/OOB fallback, produces the EXACT same final Perceus heap, status tag, array
    pointer, and array contents (`readArrObj`) as the unhoisted reference loop for ALL trip
    counts `n`, ALL initial heaps `h0` (unique `rc = 1`, shared `rc ≥ 2`, non-flat, or null),
    and ALL index/value streams (including OOB fallback midway through the loop). -/
theorem arr_uniq_hoist_loop_sound
    (idxStream : Nat → Nat) (valStream : Nat → Int)
    (n : Nat) (h0 : PerceusHeap) (arr0 : Nat) :
    let refRes   := runRefLoop idxStream valStream n 0 h0 .ok arr0
    let hoistRes := runHoistLoop idxStream valStream n h0 arr0
    hoistRes.heap = refRes.heap ∧
    hoistRes.tag  = refRes.tag ∧
    hoistRes.ptr  = refRes.ptr ∧
    readArrObj hoistRes.heap hoistRes.ptr = readArrObj refRes.heap refRes.ptr := by
  have hlock := runHoistLoopBody_lockstep (hoistPreheader h0 arr0) idxStream valStream
    n 0 h0 .ok arr0 (hoistPreheader h0 arr0).uniq0
    (hoistPreheader_establishes_inv h0 arr0)
  rcases hlock with ⟨hh, ht, hp⟩
  refine ⟨hh, ht, hp, ?_⟩
  simp only [runHoistLoop, hh, hp]

/-- info: 'ZedVerify.SlpArrUniqSound.arr_uniq_hoist_loop_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.SlpArrUniqSound.arr_uniq_hoist_loop_sound

/-- Auxiliary induction proving the hoisted loop stays on the zero-allocation fast path
    whenever `uniqBp = true` and all remaining indices are `< pre.hoistedLen`. -/
private theorem runHoistLoopBody_fast_zero_alloc (pre : HoistPre)
    (idxStream : Nat → Nat) (valStream : Nat → Int) :
    ∀ (n k : Nat) (h : PerceusHeap) (tag : SetTag) (arr : Nat),
      (∀ j, j < n → idxStream (k + j) < pre.hoistedLen) →
      let hr := runHoistLoopBody pre idxStream valStream n k h tag arr true
      hr.uniqBp = true ∧
      hr.ptr = arr ∧
      hr.heap.hdrs = h.hdrs ∧
      hr.heap.nextPtr = h.nextPtr ∧
      hr.heap.nextBuf = h.nextBuf
  | 0, _, _, _, _, _ => ⟨rfl, rfl, rfl, rfl, rfl⟩
  | n + 1, k, h, _, arr, hall => by
      have hk0 : idxStream k < pre.hoistedLen := by
        simpa using hall 0 (Nat.zero_lt_succ n)
      have hrest : ∀ j, j < n → idxStream (k + 1 + j) < pre.hoistedLen := by
        intro j hj
        have h1 := hall (j + 1) (Nat.succ_lt_succ hj)
        have heq : k + (j + 1) = k + 1 + j := by omega
        rwa [← heq]
      dsimp only [runHoistLoopBody]
      have hcond : (true && decide (idxStream k < pre.hoistedLen)) = true := by
        simp [hk0]
      simp only [stepHoisted, hcond, ↓reduceIte]
      have ih := runHoistLoopBody_fast_zero_alloc pre idxStream valStream n (k + 1)
        (writeBufInPlace h pre.hoistedDataPtr (idxStream k) (valStream k)) .ok arr hrest
      exact ⟨ih.1, ih.2.1, ih.2.2.1, ih.2.2.2.1, ih.2.2.2.2⟩

/-- Theorem 6 (`arr_uniq_hoist_fast_path_zero_alloc`):
    When `arr0` enters non-null, flat, and unique (`rc = 1`), and all `n` indices stay within
    bounds (`idxStream k < hdr.len`), the hoisted loop stays permanently on `uniqBp = true`,
    preserves `arr0` and every heap header, performs ZERO heap allocations (`nextPtr`/`nextBuf`
    unchanged), and matches the reference loop bit-for-bit. -/
theorem arr_uniq_hoist_fast_path_zero_alloc
    (idxStream : Nat → Nat) (valStream : Nat → Int)
    (n : Nat) (h0 : PerceusHeap) (arr0 : Nat) (hdr : ArrHdr)
    (hnz   : arr0 ≠ 0)
    (hhdr  : h0.hdrs arr0 = some hdr)
    (hflat : hdr.flat = true)
    (hrc   : hdr.rc = 1)
    (hall  : ∀ k, k < n → idxStream k < hdr.len) :
    let hoistRes := runHoistLoop idxStream valStream n h0 arr0
    hoistRes.uniqBp = true ∧
    hoistRes.ptr = arr0 ∧
    hoistRes.heap.hdrs = h0.hdrs ∧
    hoistRes.heap.nextPtr = h0.nextPtr ∧
    hoistRes.heap.nextBuf = h0.nextBuf := by
  have hpre : hoistPreheader h0 arr0 =
      { uniq0 := true, hoistedLen := hdr.len, hoistedDataPtr := hdr.dataPtr } := by
    simp [hoistPreheader, hnz, hhdr, hflat, hrc]
  dsimp only [runHoistLoop]
  rw [hpre]
  exact runHoistLoopBody_fast_zero_alloc
    { uniq0 := true, hoistedLen := hdr.len, hoistedDataPtr := hdr.dataPtr }
    idxStream valStream n 0 h0 .ok arr0 (by
      intro j hj
      simpa using hall j hj)

/--
info: 'ZedVerify.SlpArrUniqSound.arr_uniq_hoist_fast_path_zero_alloc' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms ZedVerify.SlpArrUniqSound.arr_uniq_hoist_fast_path_zero_alloc


/-!
===============================================================================
Part 2 Negative Controls — Dropping Either Uniqueness or Slow-Path `uniqBp` Reset
===============================================================================
-/

/-- Buggy unchecked in-place array set that omits the `rc == 1` uniqueness guard. -/
def buggyUncheckedInPlaceSet (h : PerceusHeap) (arr idx : Nat) (val : Int) : SetResult :=
  match h.hdrs arr with
  | none => { heap := h, tag := .outOfBounds, ptr := arr }
  | some hdr =>
      if idx < hdr.len then
        { heap := writeBufInPlace h hdr.dataPtr idx val, tag := .ok, ptr := arr }
      else
        { heap := h, tag := .outOfBounds, ptr := arr }

/-- Concrete shared Perceus heap (`arr = 1` with `rc = 2`, `data = #[10, 20, 30]`). -/
def sharedRc2Heap : PerceusHeap :=
  { hdrs    := fun k => if k = 1 then some { rc := 2, flat := true, len := 3, dataPtr := 1 } else none
    bufs    := fun d => if d = 1 then some #[10, 20, 30] else none
    nextPtr := 2
    nextBuf := 2 }

/-- Negative Control 2 (`neg_arr_uniq_shared_rc2_unsound`):
    When `arr = 1` enters with `rc = 2` (an aliased observer holds the same pointer `1` expecting
    `#[10, 20, 30]`):
    - Reference `s1_arr_set_checked_rc` (and the sound hoisted loop, whose preheader sets
      `uniq0 = false`) CoW-clones into pointer `2` (`#[99, 20, 30]`) and preserves the aliased
      observer's snapshot at pointer `1` (`#[10, 20, 30]`).
    - Buggy unchecked in-place mutation overwrites buffer `1` in-place, corrupting the aliased
      observer's snapshot to `#[99, 20, 30]`! -/
theorem neg_arr_uniq_shared_rc2_unsound :
    let refRes   := s1_arr_set_checked_rc sharedRc2Heap 1 0 99
    let hoistRes := runHoistLoop (fun _ => 0) (fun _ => 99) 1 sharedRc2Heap 1
    let buggyRes := buggyUncheckedInPlaceSet sharedRc2Heap 1 0 99
    readArrObj refRes.heap 1 = some { rc := 1, flat := true, len := 3, data := #[10, 20, 30] } ∧
    readArrObj refRes.heap refRes.ptr = some { rc := 1, flat := true, len := 3, data := #[99, 20, 30] } ∧
    readArrObj hoistRes.heap 1 = readArrObj refRes.heap 1 ∧
    readArrObj buggyRes.heap 1 = some { rc := 2, flat := true, len := 3, data := #[99, 20, 30] } ∧
    readArrObj buggyRes.heap 1 ≠ readArrObj refRes.heap 1 ∧
    buggyRes.heap ≠ refRes.heap := by
  have hrefObs : readArrObj (s1_arr_set_checked_rc sharedRc2Heap 1 0 99).heap 1 =
      some { rc := 1, flat := true, len := 3, data := #[10, 20, 30] } := by
    decide
  have hrefNew : readArrObj (s1_arr_set_checked_rc sharedRc2Heap 1 0 99).heap
      (s1_arr_set_checked_rc sharedRc2Heap 1 0 99).ptr =
      some { rc := 1, flat := true, len := 3, data := #[99, 20, 30] } := by
    decide
  have hhoistObs : readArrObj (runHoistLoop (fun _ => 0) (fun _ => 99) 1 sharedRc2Heap 1).heap 1 =
      readArrObj (s1_arr_set_checked_rc sharedRc2Heap 1 0 99).heap 1 := by
    decide
  have hbugObs : readArrObj (buggyUncheckedInPlaceSet sharedRc2Heap 1 0 99).heap 1 =
      some { rc := 2, flat := true, len := 3, data := #[99, 20, 30] } := by
    decide
  refine ⟨hrefObs, hrefNew, hhoistObs, hbugObs, ?_, ?_⟩
  · rw [hbugObs, hrefObs]
    decide
  · intro heq
    have hobs : readArrObj (buggyUncheckedInPlaceSet sharedRc2Heap 1 0 99).heap 1 =
        readArrObj (s1_arr_set_checked_rc sharedRc2Heap 1 0 99).heap 1 :=
      congrArg (fun h => readArrObj h 1) heq
    rw [hbugObs, hrefObs] at hobs
    cases hobs

/-- info: 'ZedVerify.SlpArrUniqSound.neg_arr_uniq_shared_rc2_unsound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.SlpArrUniqSound.neg_arr_uniq_shared_rc2_unsound

/-- Buggy hoisted step that FAILS to reset `uniqBp` to `false` after slow-path / OOB fallback. -/
def stepHoistedBuggyNoReset (pre : HoistPre) (h : PerceusHeap) (arr : Nat) (uniqBp : Bool)
    (idx : Nat) (val : Int) : HoistStepResult :=
  if uniqBp && decide (idx < pre.hoistedLen) then
    { heap   := writeBufInPlace h pre.hoistedDataPtr idx val
      tag    := .ok
      ptr    := arr
      uniqBp := uniqBp }
  else
    let r := s1_arr_set_checked_rc h arr idx val
    { heap := r.heap, tag := r.tag, ptr := r.ptr, uniqBp := uniqBp }

/-- Buggy hoisted loop body that fails to reset `uniqBp` across slow-path / OOB fallback. -/
def runBuggyHoistLoopBodyNoReset (pre : HoistPre) (idxStream : Nat → Nat) (valStream : Nat → Int) :
    Nat → Nat → PerceusHeap → SetTag → Nat → Bool → HoistStepResult
  | 0, _, h, tag, arr, uniqBp =>
      { heap := h, tag := tag, ptr := arr, uniqBp := uniqBp }
  | n + 1, k, h, _, arr, uniqBp =>
      let r := stepHoistedBuggyNoReset pre h arr uniqBp (idxStream k) (valStream k)
      runBuggyHoistLoopBodyNoReset pre idxStream valStream n (k + 1) r.heap r.tag r.ptr r.uniqBp

/-- Complete buggy hoisted loop (omits `uniqBp := false` reset on slow-path / OOB fallback). -/
def runBuggyHoistLoopNoReset (idxStream : Nat → Nat) (valStream : Nat → Int)
    (n : Nat) (h0 : PerceusHeap) (arr0 : Nat) : HoistStepResult :=
  let pre := hoistPreheader h0 arr0
  runBuggyHoistLoopBodyNoReset pre idxStream valStream n 0 h0 .ok arr0 pre.uniq0

/-- Concrete unique flat heap (`arr = 1`, `rc = 1`, `flat = true`, `len = 3`, `data = #[10, 20, 30]`). -/
def uniqueFlatHeap : PerceusHeap :=
  { hdrs    := fun k => if k = 1 then some { rc := 1, flat := true, len := 3, dataPtr := 1 } else none
    bufs    := fun d => if d = 1 then some #[10, 20, 30] else none
    nextPtr := 2
    nextBuf := 2 }

/-- Index stream triggering OOB on iteration 0 (`idx = 5 ≥ 3`), then `idx = 0` on iteration 1. -/
def oobThenZeroIdx : Nat → Nat
  | 0 => 5
  | _ => 0

/-- Value stream for Negative Control 3 (`99` on iter 0, `777` on iter 1). -/
def oobThenZeroVal : Nat → Int
  | 0 => 99
  | _ => 777

/-- Negative Control 3 (`neg_arr_uniq_oob_without_reset_unsound`):
    Suppose `arr0 = 1` enters unique (`rc = 1`, `len = 3`, `dataPtr = 1`).
    - Iteration 0 (`idx = 5 ≥ 3`) hits `#outOfBounds`: drops `arr0 = 1` (`rc := 0`, freed) and
      returns a fresh empty array `[]` at pointer `2` (`len = 0`, `dataPtr = 2`).
    - If `uniqBp` is NOT reset to `false`, iteration 1 (`idx = 0`) checks `0 < hoistedLen (= 3)`
      (true!) and writes `777` through the STALE hoisted `dataPtr = 1` belonging to the freed
      `rc = 0` object, corrupting freed buffer `1` to `#[777, 20, 30]` and silently returning `.ok`
      instead of `.outOfBounds`!
    - By contrast, the sound hoisted loop (resetting `uniqBp := false`) produces the exact same
      heap and `.outOfBounds` tag as the reference loop, leaving freed buffer `1` untouched. -/
theorem neg_arr_uniq_oob_without_reset_unsound :
    let refRes   := runRefLoop oobThenZeroIdx oobThenZeroVal 2 0 uniqueFlatHeap .ok 1
    let hoistRes := runHoistLoop oobThenZeroIdx oobThenZeroVal 2 uniqueFlatHeap 1
    let buggyRes := runBuggyHoistLoopNoReset oobThenZeroIdx oobThenZeroVal 2 uniqueFlatHeap 1
    buggyRes.heap.hdrs 1 = some { rc := 0, flat := true, len := 3, dataPtr := 1 } ∧
    buggyRes.heap.bufs 1 = some #[777, 20, 30] ∧
    refRes.heap.bufs 1 = some #[10, 20, 30] ∧
    buggyRes.tag = .ok ∧
    refRes.tag = .outOfBounds ∧
    hoistRes.heap = refRes.heap ∧
    hoistRes.tag = refRes.tag ∧
    buggyRes.heap ≠ refRes.heap := by
  have hhdr1 : (runBuggyHoistLoopNoReset oobThenZeroIdx oobThenZeroVal 2 uniqueFlatHeap 1).heap.hdrs 1 =
      some { rc := 0, flat := true, len := 3, dataPtr := 1 } := by
    decide
  have hbugBuf1 : (runBuggyHoistLoopNoReset oobThenZeroIdx oobThenZeroVal 2 uniqueFlatHeap 1).heap.bufs 1 =
      some #[777, 20, 30] := by
    decide
  have hrefBuf1 : (runRefLoop oobThenZeroIdx oobThenZeroVal 2 0 uniqueFlatHeap .ok 1).heap.bufs 1 =
      some #[10, 20, 30] := by
    decide
  have hbugTag : (runBuggyHoistLoopNoReset oobThenZeroIdx oobThenZeroVal 2 uniqueFlatHeap 1).tag = .ok := by
    decide
  have hrefTag : (runRefLoop oobThenZeroIdx oobThenZeroVal 2 0 uniqueFlatHeap .ok 1).tag = .outOfBounds := by
    decide
  have hsound := arr_uniq_hoist_loop_sound oobThenZeroIdx oobThenZeroVal 2 uniqueFlatHeap 1
  refine ⟨hhdr1, hbugBuf1, hrefBuf1, hbugTag, hrefTag, hsound.1, hsound.2.1, ?_⟩
  intro heq
  have hb : (runBuggyHoistLoopNoReset oobThenZeroIdx oobThenZeroVal 2 uniqueFlatHeap 1).heap.bufs 1 =
      (runRefLoop oobThenZeroIdx oobThenZeroVal 2 0 uniqueFlatHeap .ok 1).heap.bufs 1 :=
    congrArg (fun h => h.bufs 1) heq
  rw [hbugBuf1, hrefBuf1] at hb
  cases hb

/--
info: 'ZedVerify.SlpArrUniqSound.neg_arr_uniq_oob_without_reset_unsound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms ZedVerify.SlpArrUniqSound.neg_arr_uniq_oob_without_reset_unsound

end ZedVerify.SlpArrUniqSound
