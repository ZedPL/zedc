/-
  Zero-Trust Lean 4.36.0 Proofs: x86-64 Instruction Scheduling, Macro-Fusion Pinning,
  & Sibling Tail-Call Frame-Elision Soundness
  Repository: ZedPL/zedc (pure-Zed self-hosted compiler)
  Module: verify/lean/X64SchedTailcallSound.lean

  Formal zero-trust proofs covering two `x64_full` backend passes plus fail-closed
  negative-control counterexample theorems:

    Part 1 — Post-RA DAG List Scheduling Soundness (`zed/backend/x64_full/x64_inst_sched.zed`)
      - Positive:
          * `indep_symm`
          * `indep_commutes`
          * `disjoint_rbp_stores_commute`
          * `disjoint_rbp_store_load_commute`
          * `sched_dag_perm_equiv`
          * `list_sched_valid_preserves_state`
          * `barrier_pinning_preserves_bounds_and_bytes`
          * `cryptosafe_sched_preserves_stream`
      - Negative Controls:
          * `neg_raw_hazard_reordering_diverges`
          * `neg_war_hazard_reordering_diverges`
          * `neg_waw_hazard_reordering_diverges`
          * `neg_rflags_hazard_reordering_diverges`
          * `neg_overlapping_rbp_hazard_reordering_diverges`

    Part 2 — Macro-Fusion Pinning & Sibling Tail-Call Soundness
             (`zed/backend/x64_full/x64_inst_sched.zed`, `zed/backend/x64_full/tailcall_opt.zed`)
      - Positive:
          * `macro_fusible_writes_rflags`
          * `macro_fusion_pinning_preserves_rflags`
          * `sysv_arg_callee_regs_disjoint`
          * `epilogue_preserves_sysv_args_and_align`
          * `sibling_tailcall_sound`
          * `frameless_leaf_tailcall_sound`
      - Negative Controls:
          * `neg_unpinned_flag_clobber_breaks_jcc`
          * `neg_tailcall_pending_rc_drop_leaks_heap`
          * `neg_tailcall_gt6_gpr_args_breaks_stack_frame`

  Check with:
    lean --trust=0 -DwarningAsError=true verify/lean/X64SchedTailcallSound.lean
-/

namespace ZedVerify.X64SchedTailcallSound

/-! ============================================================================
    Part 1: Post-RA DAG List Scheduling Soundness
    ============================================================================ -/

/-- Architectural x86-64 64-bit GPR indices matching `REG` in `zed/backend/x64_full/inst.zed`. -/
def REG_RAX : Fin 16 := ⟨0, by decide⟩
def REG_RCX : Fin 16 := ⟨1, by decide⟩
def REG_RDX : Fin 16 := ⟨2, by decide⟩
def REG_RBX : Fin 16 := ⟨3, by decide⟩
def REG_RSP : Fin 16 := ⟨4, by decide⟩
def REG_RBP : Fin 16 := ⟨5, by decide⟩
def REG_RSI : Fin 16 := ⟨6, by decide⟩
def REG_RDI : Fin 16 := ⟨7, by decide⟩
def REG_R8  : Fin 16 := ⟨8, by decide⟩
def REG_R9  : Fin 16 := ⟨9, by decide⟩
def REG_R10 : Fin 16 := ⟨10, by decide⟩
def REG_R11 : Fin 16 := ⟨11, by decide⟩
def REG_R12 : Fin 16 := ⟨12, by decide⟩
def REG_R13 : Fin 16 := ⟨13, by decide⟩
def REG_R14 : Fin 16 := ⟨14, by decide⟩
def REG_R15 : Fin 16 := ⟨15, by decide⟩

/-- Architectural x86-64 machine state for post-RA basic-block scheduling:
    - `gpr`    : 16 general-purpose 64-bit registers (`rax..r15`)
    - `xmm`    : 16 XMM vector/scalar registers (`xmm0..xmm15`)
    - `rflags` : architectural condition-flag word
    - `mem`    : byte-addressed memory (`Int → Int`) -/
structure X64State where
  gpr    : Fin 16 → Int
  xmm    : Fin 16 → Int
  rflags : Int
  mem    : Int → Int

/-- Functional update on a 16-entry register file. -/
def updReg (f : Fin 16 → Int) (r : Fin 16) (v : Int) : Fin 16 → Int :=
  fun x => if x == r then v else f x

/-- Reading a register `q ≠ r` after `updReg f r v` returns `f q`. -/
private theorem updReg_ne (f : Fin 16 → Int) (r q : Fin 16) (v : Int) (hNe : q ≠ r) :
    updReg f r v q = f q := by
  simp [updReg, beq_false_of_ne hNe]

/-- Reading register `r` after `updReg f r v` returns `v`. -/
private theorem updReg_eq (f : Fin 16 → Int) (r : Fin 16) (v : Int) :
    updReg f r v r = v := by
  simp [updReg]

/-- Extracts the `k`-th little-endian byte (`0..255`) of integer `v`. -/
def byteAt (v : Int) (k : Nat) : Int :=
  (v / ((256 ^ k : Nat) : Int)) % 256

/-- Reads `sz` consecutive little-endian bytes from `m` over `[addr, addr + sz)`. -/
def readSpan (m : Int → Int) (addr : Int) : Nat → Int
  | 0 => 0
  | sz + 1 => m addr + 256 * readSpan m (addr + 1) sz

/-- Writes `sz` consecutive little-endian bytes of `val` into `m` over `[addr, addr + sz)`. -/
def writeSpan (m : Int → Int) (addr val : Int) (sz : Nat) : Int → Int :=
  fun a =>
    if addr ≤ a ∧ a < addr + (sz : Int) then
      byteAt val (a - addr).toNat
    else
      m a

/-- Byte-level memory congruence for `readSpan`. -/
private theorem readSpan_congr (m1 m2 : Int → Int) (addr : Int) :
    ∀ (sz : Nat),
      (∀ a : Int, addr ≤ a → a < addr + (sz : Int) → m1 a = m2 a) →
      readSpan m1 addr sz = readSpan m2 addr sz := by
  intro sz
  induction sz generalizing addr with
  | zero => intro _; rfl
  | succ k ih =>
    intro hEq
    simp only [readSpan]
    have h0 : m1 addr = m2 addr := hEq addr (Int.le_refl _) (by omega)
    have hRest : readSpan m1 (addr + 1) k = readSpan m2 (addr + 1) k :=
      ih (addr + 1) (fun a hLo hHi => hEq a (by omega) (by omega))
    rw [h0, hRest]

/-- Writing `[addr, addr + sz)` does not affect any byte outside `[addr, addr + sz)`. -/
private theorem writeSpan_outside (m : Int → Int) (addr val : Int) (sz : Nat) (a : Int)
    (hOut : ¬ (addr ≤ a ∧ a < addr + (sz : Int))) :
    writeSpan m addr val sz a = m a := by
  simp [writeSpan, hOut]

/-- Total computable bitwise AND on `Int` (used by `and_rr`/`and_ri`/`test_rr`). -/
def intAnd (a b : Int) : Int :=
  Int.ofNat (a.natAbs &&& b.natAbs)

/-- Total computable bitwise XOR on `Int` (used by `xor_rr`). -/
def intXor (a b : Int) : Int :=
  Int.ofNat (a.natAbs ^^^ b.natAbs)

/-- Evaluates an x86-64 condition code (`CC` in `inst.zed`) against `rflags`. -/
def condHolds (cc : Nat) (fl : Int) : Bool :=
  match cc with
  | 4  => decide (fl = 0)   -- e / z
  | 5  => decide (fl ≠ 0)   -- ne / nz
  | 12 => decide (fl < 0)   -- l
  | 13 => decide (fl ≥ 0)   -- ge
  | 14 => decide (fl ≤ 0)   -- le
  | 15 => decide (fl > 0)   -- g
  | _  => decide (fl ≠ 0)

/-- Post-regalloc x86-64 instructions modeled after `desc_gpr`/`desc_mem_fp` in
    `zed/backend/x64_full/x64_inst_sched.zed`. -/
inductive X64Inst where
  | movRR    (dst src : Fin 16)
  | movImm   (dst : Fin 16) (imm : Int)
  | leaMem   (dst base : Fin 16) (disp : Int)
  | addRR    (dst src : Fin 16)
  | addRI    (dst : Fin 16) (imm : Int)
  | subRR    (dst src : Fin 16)
  | subRI    (dst : Fin 16) (imm : Int)
  | andRR    (dst src : Fin 16)
  | andRI    (dst : Fin 16) (imm : Int)
  | xorRR    (dst src : Fin 16)
  | imulRR   (dst src : Fin 16)
  | cmpRR    (lhs rhs : Fin 16)
  | cmpRI    (lhs : Fin 16) (imm : Int)
  | testRR   (lhs rhs : Fin 16)
  | setCC    (cc : Nat) (dst : Fin 16)
  | cmovCC   (cc : Nat) (dst src : Fin 16)
  | movsdRR  (dst src : Fin 16)
  | addsdRR  (dst src : Fin 16)
  | ucomisd  (lhs rhs : Fin 16)
  | loadGpr  (dst base : Fin 16) (disp : Int) (sz : Nat)
  | storeGpr (base src : Fin 16) (disp : Int) (sz : Nat)
  | loadXmm  (dst base : Fin 16) (disp : Int) (sz : Nat)
  | storeXmm (base src : Fin 16) (disp : Int) (sz : Nat)
  | jcc      (cc : Nat) (disp : Int)
  | nop
  deriving DecidableEq, Repr

/-- Memory access descriptor matching `f_mem_r`/`f_mem_w`/`f_rbp_s`/`off`/`sz` in
    `zed/backend/x64_full/x64_inst_sched.zed`. -/
structure MemDesc where
  isRead  : Bool
  isWrite : Bool
  isRbp   : Bool
  off     : Int
  sz      : Nat
  deriving DecidableEq, Repr

/-- Empty (non-memory) access descriptor. -/
def MemDesc.none : MemDesc :=
  { isRead := false, isWrite := false, isRbp := false, off := 0, sz := 0 }

/-- Instruction resource & latency descriptor matching `InstDesc` in `x64_inst_sched.zed`. -/
structure InstDesc where
  readGpr    : List (Fin 16)
  writeGpr   : List (Fin 16)
  readXmm    : List (Fin 16)
  writeXmm   : List (Fin 16)
  readFlags  : Bool
  writeFlags : Bool
  mem        : MemDesc
  isBarrier  : Bool
  lat        : Nat
  deriving DecidableEq, Repr

/-- Frame/stack pointer write barrier check matching `fp_bar` in `x64_inst_sched.zed`. -/
def writesFrameOrStack (wg : List (Fin 16)) : Bool :=
  wg.contains REG_RBP || wg.contains REG_RSP

/-- Exact `X64Inst → InstDesc` classifier matching `desc_gpr` and `desc_mem_fp` in
    `zed/backend/x64_full/x64_inst_sched.zed`. -/
def descOf : X64Inst → InstDesc
  | .movRR dst src =>
    { readGpr := [src], writeGpr := [dst], readXmm := [], writeXmm := [],
      readFlags := false, writeFlags := false, mem := .none,
      isBarrier := writesFrameOrStack [dst], lat := 1 }
  | .movImm dst _ =>
    { readGpr := [], writeGpr := [dst], readXmm := [], writeXmm := [],
      readFlags := false, writeFlags := false, mem := .none,
      isBarrier := writesFrameOrStack [dst], lat := 1 }
  | .leaMem dst base _ =>
    { readGpr := [base], writeGpr := [dst], readXmm := [], writeXmm := [],
      readFlags := false, writeFlags := false, mem := .none,
      isBarrier := writesFrameOrStack [dst], lat := 1 }
  | .addRR dst src =>
    { readGpr := [dst, src], writeGpr := [dst], readXmm := [], writeXmm := [],
      readFlags := false, writeFlags := true, mem := .none,
      isBarrier := writesFrameOrStack [dst], lat := 1 }
  | .addRI dst _ =>
    { readGpr := [dst], writeGpr := [dst], readXmm := [], writeXmm := [],
      readFlags := false, writeFlags := true, mem := .none,
      isBarrier := writesFrameOrStack [dst], lat := 1 }
  | .subRR dst src =>
    { readGpr := [dst, src], writeGpr := [dst], readXmm := [], writeXmm := [],
      readFlags := false, writeFlags := true, mem := .none,
      isBarrier := writesFrameOrStack [dst], lat := 1 }
  | .subRI dst _ =>
    { readGpr := [dst], writeGpr := [dst], readXmm := [], writeXmm := [],
      readFlags := false, writeFlags := true, mem := .none,
      isBarrier := writesFrameOrStack [dst], lat := 1 }
  | .andRR dst src =>
    { readGpr := [dst, src], writeGpr := [dst], readXmm := [], writeXmm := [],
      readFlags := false, writeFlags := true, mem := .none,
      isBarrier := writesFrameOrStack [dst], lat := 1 }
  | .andRI dst _ =>
    { readGpr := [dst], writeGpr := [dst], readXmm := [], writeXmm := [],
      readFlags := false, writeFlags := true, mem := .none,
      isBarrier := writesFrameOrStack [dst], lat := 1 }
  | .xorRR dst src =>
    { readGpr := if dst == src then [] else [dst, src],
      writeGpr := [dst], readXmm := [], writeXmm := [],
      readFlags := false, writeFlags := true, mem := .none,
      isBarrier := writesFrameOrStack [dst], lat := 1 }
  | .imulRR dst src =>
    { readGpr := [dst, src], writeGpr := [dst], readXmm := [], writeXmm := [],
      readFlags := false, writeFlags := true, mem := .none,
      isBarrier := writesFrameOrStack [dst], lat := 3 }
  | .cmpRR lhs rhs =>
    { readGpr := [lhs, rhs], writeGpr := [], readXmm := [], writeXmm := [],
      readFlags := false, writeFlags := true, mem := .none,
      isBarrier := false, lat := 1 }
  | .cmpRI lhs _ =>
    { readGpr := [lhs], writeGpr := [], readXmm := [], writeXmm := [],
      readFlags := false, writeFlags := true, mem := .none,
      isBarrier := false, lat := 1 }
  | .testRR lhs rhs =>
    { readGpr := [lhs, rhs], writeGpr := [], readXmm := [], writeXmm := [],
      readFlags := false, writeFlags := true, mem := .none,
      isBarrier := false, lat := 1 }
  | .setCC _ dst =>
    { readGpr := [dst], writeGpr := [dst], readXmm := [], writeXmm := [],
      readFlags := true, writeFlags := false, mem := .none,
      isBarrier := writesFrameOrStack [dst], lat := 1 }
  | .cmovCC _ dst src =>
    { readGpr := [dst, src], writeGpr := [dst], readXmm := [], writeXmm := [],
      readFlags := true, writeFlags := false, mem := .none,
      isBarrier := writesFrameOrStack [dst], lat := 1 }
  | .movsdRR dst src =>
    { readGpr := [], writeGpr := [], readXmm := [dst, src], writeXmm := [dst],
      readFlags := false, writeFlags := false, mem := .none,
      isBarrier := false, lat := 1 }
  | .addsdRR dst src =>
    { readGpr := [], writeGpr := [], readXmm := [dst, src], writeXmm := [dst],
      readFlags := false, writeFlags := false, mem := .none,
      isBarrier := false, lat := 3 }
  | .ucomisd lhs rhs =>
    { readGpr := [], writeGpr := [], readXmm := [lhs, rhs], writeXmm := [],
      readFlags := false, writeFlags := true, mem := .none,
      isBarrier := false, lat := 2 }
  | .loadGpr dst base disp sz =>
    { readGpr := [base], writeGpr := [dst], readXmm := [], writeXmm := [],
      readFlags := false, writeFlags := false,
      mem := { isRead := true, isWrite := false, isRbp := (base == REG_RBP), off := disp, sz := sz },
      isBarrier := writesFrameOrStack [dst], lat := 4 }
  | .storeGpr base src disp sz =>
    { readGpr := [base, src], writeGpr := [], readXmm := [], writeXmm := [],
      readFlags := false, writeFlags := false,
      mem := { isRead := false, isWrite := true, isRbp := (base == REG_RBP), off := disp, sz := sz },
      isBarrier := false, lat := 1 }
  | .loadXmm dst base disp sz =>
    { readGpr := [base], writeGpr := [], readXmm := [], writeXmm := [dst],
      readFlags := false, writeFlags := false,
      mem := { isRead := true, isWrite := false, isRbp := (base == REG_RBP), off := disp, sz := sz },
      isBarrier := false, lat := 4 }
  | .storeXmm base src disp sz =>
    { readGpr := [base], writeGpr := [], readXmm := [src], writeXmm := [],
      readFlags := false, writeFlags := false,
      mem := { isRead := false, isWrite := true, isRbp := (base == REG_RBP), off := disp, sz := sz },
      isBarrier := false, lat := 1 }
  | .jcc _ _ =>
    { readGpr := [], writeGpr := [], readXmm := [], writeXmm := [],
      readFlags := true, writeFlags := false, mem := .none,
      isBarrier := true, lat := 1 }
  | .nop =>
    { readGpr := [], writeGpr := [], readXmm := [], writeXmm := [],
      readFlags := false, writeFlags := false, mem := .none,
      isBarrier := false, lat := 1 }

/-- Single-instruction architectural operational semantics `eval u s`. -/
def eval (u : X64Inst) (s : X64State) : X64State :=
  match u with
  | .movRR dst src =>
    { s with gpr := updReg s.gpr dst (s.gpr src) }
  | .movImm dst imm =>
    { s with gpr := updReg s.gpr dst imm }
  | .leaMem dst base disp =>
    { s with gpr := updReg s.gpr dst (s.gpr base + disp) }
  | .addRR dst src =>
    let res := s.gpr dst + s.gpr src
    { s with gpr := updReg s.gpr dst res, rflags := res }
  | .addRI dst imm =>
    let res := s.gpr dst + imm
    { s with gpr := updReg s.gpr dst res, rflags := res }
  | .subRR dst src =>
    let res := s.gpr dst - s.gpr src
    { s with gpr := updReg s.gpr dst res, rflags := res }
  | .subRI dst imm =>
    let res := s.gpr dst - imm
    { s with gpr := updReg s.gpr dst res, rflags := res }
  | .andRR dst src =>
    let res := intAnd (s.gpr dst) (s.gpr src)
    { s with gpr := updReg s.gpr dst res, rflags := res }
  | .andRI dst imm =>
    let res := intAnd (s.gpr dst) imm
    { s with gpr := updReg s.gpr dst res, rflags := res }
  | .xorRR dst src =>
    let res := if dst == src then 0 else intXor (s.gpr dst) (s.gpr src)
    { s with gpr := updReg s.gpr dst res, rflags := res }
  | .imulRR dst src =>
    let res := s.gpr dst * s.gpr src
    { s with gpr := updReg s.gpr dst res, rflags := res }
  | .cmpRR lhs rhs =>
    { s with rflags := s.gpr lhs - s.gpr rhs }
  | .cmpRI lhs imm =>
    { s with rflags := s.gpr lhs - imm }
  | .testRR lhs rhs =>
    { s with rflags := intAnd (s.gpr lhs) (s.gpr rhs) }
  | .setCC cc dst =>
    let res := if condHolds cc s.rflags then 1 else 0
    { s with gpr := updReg s.gpr dst res }
  | .cmovCC cc dst src =>
    let res := if condHolds cc s.rflags then s.gpr src else s.gpr dst
    { s with gpr := updReg s.gpr dst res }
  | .movsdRR dst src =>
    { s with xmm := updReg s.xmm dst (s.xmm src) }
  | .addsdRR dst src =>
    { s with xmm := updReg s.xmm dst (s.xmm dst + s.xmm src) }
  | .ucomisd lhs rhs =>
    { s with rflags := s.xmm lhs - s.xmm rhs }
  | .loadGpr dst base disp sz =>
    { s with gpr := updReg s.gpr dst (readSpan s.mem (s.gpr base + disp) sz) }
  | .storeGpr base src disp sz =>
    { s with mem := writeSpan s.mem (s.gpr base + disp) (s.gpr src) sz }
  | .loadXmm dst base disp sz =>
    { s with xmm := updReg s.xmm dst (readSpan s.mem (s.gpr base + disp) sz) }
  | .storeXmm base src disp sz =>
    { s with mem := writeSpan s.mem (s.gpr base + disp) (s.xmm src) sz }
  | .jcc _ _ => s
  | .nop => s

/-- Sequential execution of a basic-block instruction slice `bb` starting from `s`. -/
def evalSeq (s : X64State) (bb : List X64Inst) : X64State :=
  bb.foldl (fun st inst => eval inst st) s

/-- Boolean overlap test between two register lists. -/
def listOverlaps (xs ys : List (Fin 16)) : Bool :=
  xs.any (fun r => ys.contains r)

/-- Disjointness predicate for two `[rbp + off .. off + sz)` stack-frame spans. -/
def rbpSpansDisjoint (off1 : Int) (sz1 : Nat) (off2 : Int) (sz2 : Nat) : Prop :=
  off1 + (sz1 : Int) ≤ off2 ∨ off2 + (sz2 : Int) ≤ off1

/-- Conservative memory aliasing predicate matching `mem_aliases` in
    `zed/backend/x64_full/x64_inst_sched.zed`:
    `false` ONLY when neither writes, one does not access memory, or both are
    disjoint fixed-frame `[rbp + off .. off + sz)` slots. -/
def memAliases (a b : MemDesc) : Bool :=
  if !(a.isWrite || b.isWrite) then false
  else if !(a.isRead || a.isWrite) || !(b.isRead || b.isWrite) then false
  else if a.isRbp && b.isRbp then
    !(decide (a.off + (a.sz : Int) ≤ b.off ∨ b.off + (b.sz : Int) ≤ a.off))
  else true

/-- Exact DAG edge latency (`0` = independent, `≥ 1` = dependent) from earlier `u`
    to later `v`, matching `dep_latency` + barrier pinning in `x64_inst_sched.zed`. -/
def depLatency (u v : X64Inst) : Nat :=
  let du := descOf u
  let dv := descOf v
  if du.isBarrier || dv.isBarrier then 1
  else
    let raw :=
      listOverlaps du.writeGpr dv.readGpr ||
      listOverlaps du.writeXmm dv.readXmm ||
      (du.writeFlags && dv.readFlags)
    let warWaw :=
      listOverlaps du.readGpr dv.writeGpr ||
      listOverlaps du.writeGpr dv.writeGpr ||
      listOverlaps du.readXmm dv.writeXmm ||
      listOverlaps du.writeXmm dv.writeXmm ||
      (du.readFlags && dv.writeFlags) ||
      (du.writeFlags && dv.writeFlags)
    let mem := memAliases du.mem dv.mem
    if raw || (mem && du.mem.isWrite && dv.mem.isRead) then du.lat
    else if warWaw || mem then 1
    else 0

/-- Exact instruction independence (`depLatency u v = 0`): no barrier, no RAW/WAR/WAW
    on GPR/XMM/RFLAGS, and no conservative memory alias. -/
def Indep (u v : X64Inst) : Prop :=
  depLatency u v = 0

instance : DecidableRel Indep :=
  fun u v => inferInstanceAs (Decidable (depLatency u v = 0))

/-- Helper: every instruction descriptor has positive latency (`lat ≥ 1`). -/
private theorem descOf_lat_pos (u : X64Inst) : 0 < (descOf u).lat := by
  cases u <;> simp [descOf]

/-- Helper: `listOverlaps` is equivalent to sharing a common element. -/
private theorem listOverlaps_eq_false_iff (xs ys : List (Fin 16)) :
    listOverlaps xs ys = false ↔ ∀ r, r ∈ xs → r ∉ ys := by
  simp only [listOverlaps, List.any_eq_false, List.elem_eq_mem, decide_eq_true_eq]

/-- Helper: `listOverlaps` is symmetric. -/
private theorem listOverlaps_symm (xs ys : List (Fin 16)) :
    listOverlaps xs ys = listOverlaps ys xs := by
  cases h1 : listOverlaps xs ys with
  | false =>
    rw [listOverlaps_eq_false_iff] at h1
    symm
    rw [listOverlaps_eq_false_iff]
    intro r hr hy
    exact h1 r hy hr
  | true =>
    cases h2 : listOverlaps ys xs with
    | true => rfl
    | false =>
      rw [listOverlaps_eq_false_iff] at h2
      have h3 : listOverlaps xs ys = false := by
        rw [listOverlaps_eq_false_iff]
        intro r hx hy
        exact h2 r hy hx
      rw [h3] at h1
      contradiction

/-- Helper: `memAliases` is symmetric. -/
private theorem memAliases_symm (a b : MemDesc) : memAliases a b = memAliases b a := by
  unfold memAliases
  have hOr1 : (a.isWrite || b.isWrite) = (b.isWrite || a.isWrite) := Bool.or_comm _ _
  have hOr2 : (!(a.isRead || a.isWrite) || !(b.isRead || b.isWrite)) =
              (!(b.isRead || b.isWrite) || !(a.isRead || a.isWrite)) := Bool.or_comm _ _
  have hAnd : (a.isRbp && b.isRbp) = (b.isRbp && a.isRbp) := Bool.and_comm _ _
  have hDisj : decide (a.off + (a.sz : Int) ≤ b.off ∨ b.off + (b.sz : Int) ≤ a.off) =
               decide (b.off + (b.sz : Int) ≤ a.off ∨ a.off + (a.sz : Int) ≤ b.off) := by
    by_cases h : a.off + (a.sz : Int) ≤ b.off ∨ b.off + (b.sz : Int) ≤ a.off
    · have h' : b.off + (b.sz : Int) ≤ a.off ∨ a.off + (a.sz : Int) ≤ b.off := Or.symm h
      simp [h, h']
    · have h' : ¬ (b.off + (b.sz : Int) ≤ a.off ∨ a.off + (a.sz : Int) ≤ b.off) :=
        fun hc => h (Or.symm hc)
      simp [h, h']
  rw [hOr1, hOr2, hAnd, hDisj]

/-- Structured decomposition of `Indep u v` into all individual hazard-freedom conditions. -/
private theorem indep_iff_parts (u v : X64Inst) :
    Indep u v ↔
      (descOf u).isBarrier = false ∧
      (descOf v).isBarrier = false ∧
      (∀ r, r ∈ (descOf u).writeGpr → r ∉ (descOf v).readGpr) ∧
      (∀ r, r ∈ (descOf u).readGpr → r ∉ (descOf v).writeGpr) ∧
      (∀ r, r ∈ (descOf u).writeGpr → r ∉ (descOf v).writeGpr) ∧
      (∀ x, x ∈ (descOf u).writeXmm → x ∉ (descOf v).readXmm) ∧
      (∀ x, x ∈ (descOf u).readXmm → x ∉ (descOf v).writeXmm) ∧
      (∀ x, x ∈ (descOf u).writeXmm → x ∉ (descOf v).writeXmm) ∧
      ((descOf u).writeFlags = true → (descOf v).readFlags = false) ∧
      ((descOf u).readFlags = true → (descOf v).writeFlags = false) ∧
      ((descOf u).writeFlags = true → (descOf v).writeFlags = false) ∧
      memAliases (descOf u).mem (descOf v).mem = false := by
  have hLatPos : (descOf u).lat ≠ 0 := Nat.ne_of_gt (descOf_lat_pos u)
  unfold Indep depLatency
  dsimp only
  constructor
  · intro h0
    have hNotBar : ((descOf u).isBarrier || (descOf v).isBarrier) = false := by
      cases hb : ((descOf u).isBarrier || (descOf v).isBarrier)
      · rfl
      · simp [hb] at h0
    simp only [hNotBar, Bool.false_eq_true, ↓reduceIte] at h0
    have hRawF : (listOverlaps (descOf u).writeGpr (descOf v).readGpr ||
                  listOverlaps (descOf u).writeXmm (descOf v).readXmm ||
                  ((descOf u).writeFlags && (descOf v).readFlags) ||
                  (memAliases (descOf u).mem (descOf v).mem &&
                    (descOf u).mem.isWrite && (descOf v).mem.isRead)) = false := by
      cases hr : (listOverlaps (descOf u).writeGpr (descOf v).readGpr ||
                  listOverlaps (descOf u).writeXmm (descOf v).readXmm ||
                  ((descOf u).writeFlags && (descOf v).readFlags) ||
                  (memAliases (descOf u).mem (descOf v).mem &&
                    (descOf u).mem.isWrite && (descOf v).mem.isRead))
      · rfl
      · simp [hr, hLatPos] at h0
    simp only [hRawF, Bool.false_eq_true, ↓reduceIte] at h0
    have hWarF : (listOverlaps (descOf u).readGpr (descOf v).writeGpr ||
                  listOverlaps (descOf u).writeGpr (descOf v).writeGpr ||
                  listOverlaps (descOf u).readXmm (descOf v).writeXmm ||
                  listOverlaps (descOf u).writeXmm (descOf v).writeXmm ||
                  ((descOf u).readFlags && (descOf v).writeFlags) ||
                  ((descOf u).writeFlags && (descOf v).writeFlags) ||
                  memAliases (descOf u).mem (descOf v).mem) = false := by
      cases hw : (listOverlaps (descOf u).readGpr (descOf v).writeGpr ||
                  listOverlaps (descOf u).writeGpr (descOf v).writeGpr ||
                  listOverlaps (descOf u).readXmm (descOf v).writeXmm ||
                  listOverlaps (descOf u).writeXmm (descOf v).writeXmm ||
                  ((descOf u).readFlags && (descOf v).writeFlags) ||
                  ((descOf u).writeFlags && (descOf v).writeFlags) ||
                  memAliases (descOf u).mem (descOf v).mem)
      · rfl
      · simp [hw] at h0
    simp only [Bool.or_eq_false_iff, Bool.and_eq_false_iff] at hNotBar hRawF hWarF
    refine ⟨hNotBar.1, hNotBar.2,
      (listOverlaps_eq_false_iff _ _).mp hRawF.1.1.1,
      (listOverlaps_eq_false_iff _ _).mp hWarF.1.1.1.1.1.1,
      (listOverlaps_eq_false_iff _ _).mp hWarF.1.1.1.1.1.2,
      (listOverlaps_eq_false_iff _ _).mp hRawF.1.1.2,
      (listOverlaps_eq_false_iff _ _).mp hWarF.1.1.1.1.2,
      (listOverlaps_eq_false_iff _ _).mp hWarF.1.1.1.2,
      ?_, ?_, ?_, hWarF.2⟩
    · intro hu; rcases hRawF.1.2 with h | h <;> simp_all
    · intro hu; rcases hWarF.1.1.2 with h | h <;> simp_all
    · intro hu; rcases hWarF.1.2 with h | h <;> simp_all
  · rintro ⟨hb1, hb2, hG1, hG2, hG3, hX1, hX2, hX3, hF1, hF2, hF3, hMem⟩
    have hO1 := (listOverlaps_eq_false_iff _ _).mpr hG1
    have hO2 := (listOverlaps_eq_false_iff _ _).mpr hG2
    have hO3 := (listOverlaps_eq_false_iff _ _).mpr hG3
    have hO4 := (listOverlaps_eq_false_iff _ _).mpr hX1
    have hO5 := (listOverlaps_eq_false_iff _ _).mpr hX2
    have hO6 := (listOverlaps_eq_false_iff _ _).mpr hX3
    have hB1 : ((descOf u).writeFlags && (descOf v).readFlags) = false := by
      cases hu : (descOf u).writeFlags
      · rfl
      · simp [hF1 hu]
    have hB2 : ((descOf u).readFlags && (descOf v).writeFlags) = false := by
      cases hu : (descOf u).readFlags
      · rfl
      · simp [hF2 hu]
    have hB3 : ((descOf u).writeFlags && (descOf v).writeFlags) = false := by
      cases hu : (descOf u).writeFlags
      · rfl
      · simp [hF3 hu]
    simp [hb1, hb2, hO1, hO2, hO3, hO4, hO5, hO6, hB1, hB2, hB3, hMem]

/-- Helper: one direction of `Indep` symmetry. -/
private theorem indep_symm_aux (u v : X64Inst) (h : Indep u v) : Indep v u := by
  rw [indep_iff_parts] at h ⊢
  rcases h with ⟨hb1, hb2, hG1, hG2, hG3, hX1, hX2, hX3, hF1, hF2, hF3, hMem⟩
  refine ⟨hb2, hb1,
    fun r hv hu => hG2 r hu hv,
    fun r hv hu => hG1 r hu hv,
    fun r hv hu => hG3 r hu hv,
    fun x hv hu => hX2 x hu hv,
    fun x hv hu => hX1 x hu hv,
    fun x hv hu => hX3 x hu hv,
    ?_, ?_, ?_, ?_⟩
  · intro hv
    cases hu : (descOf u).readFlags with
    | false => rfl
    | true => have := hF2 hu; simp_all
  · intro hv
    cases hu : (descOf u).writeFlags with
    | false => rfl
    | true => have := hF1 hu; simp_all
  · intro hv
    cases hu : (descOf u).writeFlags with
    | false => rfl
    | true => have := hF3 hu; simp_all
  · rw [memAliases_symm]; exact hMem

/-- **Theorem 1 (`indep_symm`)**:
    Instruction independence (`depLatency u v = 0`) is exact and symmetric:
    `Indep u v ↔ Indep v u`. -/
theorem indep_symm (u v : X64Inst) : Indep u v ↔ Indep v u :=
  ⟨indep_symm_aux u v, indep_symm_aux v u⟩

/--
info: 'ZedVerify.X64SchedTailcallSound.indep_symm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.X64SchedTailcallSound.indep_symm

/-- Memory range read by `u` in state `s` (if `u` is a memory load). -/
def readMemRange (u : X64Inst) (s : X64State) : Option (Int × Nat) :=
  match u with
  | .loadGpr _ base disp sz => some (s.gpr base + disp, sz)
  | .loadXmm _ base disp sz => some (s.gpr base + disp, sz)
  | _ => none

/-- Memory range written by `u` in state `s` (if `u` is a memory store). -/
def writeMemRange (u : X64Inst) (s : X64State) : Option (Int × Nat) :=
  match u with
  | .storeGpr base _ disp sz => some (s.gpr base + disp, sz)
  | .storeXmm base _ disp sz => some (s.gpr base + disp, sz)
  | _ => none

/-- Predicate stating that byte address `a` lies inside an optional memory span. -/
def InMemRange (rng : Option (Int × Nat)) (a : Int) : Prop :=
  match rng with
  | none => False
  | some (addr, sz) => addr ≤ a ∧ a < addr + (sz : Int)

/-- Frame lemma (GPR): `eval u s` leaves every GPR outside `(descOf u).writeGpr` unchanged. -/
private theorem eval_gpr_outside (u : X64Inst) (s : X64State) (r : Fin 16)
    (hNotW : r ∉ (descOf u).writeGpr) :
    (eval u s).gpr r = s.gpr r := by
  cases u <;> simp only [descOf, eval] at hNotW ⊢
  all_goals try rfl
  all_goals exact updReg_ne _ _ _ _ (by simpa using hNotW)

/-- Frame lemma (XMM): `eval u s` leaves every XMM outside `(descOf u).writeXmm` unchanged. -/
private theorem eval_xmm_outside (u : X64Inst) (s : X64State) (x : Fin 16)
    (hNotW : x ∉ (descOf u).writeXmm) :
    (eval u s).xmm x = s.xmm x := by
  cases u <;> simp only [descOf, eval] at hNotW ⊢
  all_goals try rfl
  all_goals exact updReg_ne _ _ _ _ (by simpa using hNotW)

/-- Frame lemma (RFLAGS): `eval u s` leaves `rflags` unchanged when `writeFlags = false`. -/
private theorem eval_rflags_outside (u : X64Inst) (s : X64State)
    (hNotW : (descOf u).writeFlags = false) :
    (eval u s).rflags = s.rflags := by
  cases u <;> simp only [descOf, eval] at hNotW ⊢ <;> try rfl
  all_goals contradiction

/-- Frame lemma (Memory): `eval u s` leaves every byte outside `writeMemRange u s` unchanged. -/
private theorem eval_mem_outside (u : X64Inst) (s : X64State) (a : Int)
    (hOut : ¬ InMemRange (writeMemRange u s) a) :
    (eval u s).mem a = s.mem a := by
  cases u <;> simp only [writeMemRange, InMemRange, eval] at hOut ⊢
  all_goals try rfl
  all_goals exact writeSpan_outside _ _ _ _ _ hOut

/-- Helper: `writeMemRange u s = some (addr, sz)` implies `(descOf u).mem.isWrite = true`
    and if `(descOf u).mem.isRbp = true` then `addr = s.gpr REG_RBP + (descOf u).mem.off` and `sz = (descOf u).mem.sz`. -/
private theorem writeMemRange_spec (u : X64Inst) (s : X64State) (addr : Int) (sz : Nat)
    (hW : writeMemRange u s = some (addr, sz)) :
    (descOf u).mem.isWrite = true ∧
    ((descOf u).mem.isRbp = true →
      addr = s.gpr REG_RBP + (descOf u).mem.off ∧ sz = (descOf u).mem.sz) := by
  cases u with
  | storeGpr base src disp sz0 =>
    simp only [writeMemRange, Option.some.injEq, Prod.mk.injEq] at hW
    rcases hW with ⟨rfl, rfl⟩
    refine ⟨by simp [descOf], ?_⟩
    intro hRbp
    simp only [descOf, beq_iff_eq] at hRbp ⊢
    exact ⟨by rw [hRbp], trivial⟩
  | storeXmm base src disp sz0 =>
    simp only [writeMemRange, Option.some.injEq, Prod.mk.injEq] at hW
    rcases hW with ⟨rfl, rfl⟩
    refine ⟨by simp [descOf], ?_⟩
    intro hRbp
    simp only [descOf, beq_iff_eq] at hRbp ⊢
    exact ⟨by rw [hRbp], trivial⟩
  | _ => simp [writeMemRange] at hW

/-- Helper: `readMemRange u s = some (addr, sz)` implies `(descOf u).mem.isRead = true`
    and if `(descOf u).mem.isRbp = true` then `addr = s.gpr REG_RBP + (descOf u).mem.off` and `sz = (descOf u).mem.sz`. -/
private theorem readMemRange_spec (u : X64Inst) (s : X64State) (addr : Int) (sz : Nat)
    (hR : readMemRange u s = some (addr, sz)) :
    (descOf u).mem.isRead = true ∧
    ((descOf u).mem.isRbp = true →
      addr = s.gpr REG_RBP + (descOf u).mem.off ∧ sz = (descOf u).mem.sz) := by
  cases u with
  | loadGpr dst base disp sz0 =>
    simp only [readMemRange, Option.some.injEq, Prod.mk.injEq] at hR
    rcases hR with ⟨rfl, rfl⟩
    refine ⟨by simp [descOf], ?_⟩
    intro hRbp
    simp only [descOf, beq_iff_eq] at hRbp ⊢
    exact ⟨by rw [hRbp], trivial⟩
  | loadXmm dst base disp sz0 =>
    simp only [readMemRange, Option.some.injEq, Prod.mk.injEq] at hR
    rcases hR with ⟨rfl, rfl⟩
    refine ⟨by simp [descOf], ?_⟩
    intro hRbp
    simp only [descOf, beq_iff_eq] at hRbp ⊢
    exact ⟨by rw [hRbp], trivial⟩
  | _ => simp [readMemRange] at hR

/-- Helper: if `memAliases a b = false` while `a.isWrite = true` and `(b.isRead || b.isWrite) = true`,
    then both accesses are fixed-frame `[rbp + off .. off + sz)` slots with disjoint intervals. -/
private theorem memAliases_false_implies_rbp_disjoint (a b : MemDesc)
    (hNoAlias : memAliases a b = false)
    (hAW : a.isWrite = true)
    (hBAcc : (b.isRead || b.isWrite) = true) :
    a.isRbp = true ∧ b.isRbp = true ∧ rbpSpansDisjoint a.off a.sz b.off b.sz := by
  unfold memAliases at hNoAlias
  have h1 : (a.isWrite || b.isWrite) = true := by simp [hAW]
  have h2 : (a.isRead || a.isWrite) = true := by simp [hAW]
  simp only [h1, h2, hBAcc, Bool.not_true, Bool.or_self, Bool.false_eq_true, ↓reduceIte] at hNoAlias
  cases hRbp : (a.isRbp && b.isRbp) with
  | false => simp [hRbp] at hNoAlias
  | true =>
    simp only [hRbp, ↓reduceIte, Bool.not_eq_false', decide_eq_true_eq] at hNoAlias
    simp only [Bool.and_eq_true] at hRbp
    exact ⟨hRbp.1, hRbp.2, hNoAlias⟩

/-- Helper: if `Indep u v`, then `u`'s written memory range and `v`'s read memory range
    are byte-disjoint in state `s`. -/
private theorem indep_write_read_mem_disjoint (u v : X64Inst) (s : X64State)
    (hInd : Indep u v) (a : Int)
    (hInRead : InMemRange (readMemRange v s) a) :
    ¬ InMemRange (writeMemRange u s) a := by
  intro hInWrite
  cases hW : writeMemRange u s with
  | none => simp [hW, InMemRange] at hInWrite
  | some p1 =>
    rcases p1 with ⟨addr1, sz1⟩
    cases hR : readMemRange v s with
    | none => simp [hR, InMemRange] at hInRead
    | some p2 =>
      rcases p2 with ⟨addr2, sz2⟩
      simp only [hW, InMemRange] at hInWrite
      simp only [hR, InMemRange] at hInRead
      have hParts := (indep_iff_parts u v).mp hInd
      have hMemNoAlias := hParts.2.2.2.2.2.2.2.2.2.2.2
      have hSpecW := writeMemRange_spec u s addr1 sz1 hW
      have hSpecR := readMemRange_spec v s addr2 sz2 hR
      have hDisj := memAliases_false_implies_rbp_disjoint (descOf u).mem (descOf v).mem
        hMemNoAlias hSpecW.1 (by simp [hSpecR.1])
      rcases hDisj with ⟨hRbpU, hRbpV, hOffDisj⟩
      rcases hSpecW.2 hRbpU with ⟨rfl, rfl⟩
      rcases hSpecR.2 hRbpV with ⟨rfl, rfl⟩
      rcases hOffDisj with hLe | hLe <;> omega

/-- Helper: if `Indep u v`, then `u`'s written memory range and `v`'s written memory range
    are byte-disjoint in state `s`. -/
private theorem indep_write_write_mem_disjoint (u v : X64Inst) (s : X64State)
    (hInd : Indep u v) (a : Int)
    (hInW2 : InMemRange (writeMemRange v s) a) :
    ¬ InMemRange (writeMemRange u s) a := by
  intro hInW1
  cases hW1 : writeMemRange u s with
  | none => simp [hW1, InMemRange] at hInW1
  | some p1 =>
    rcases p1 with ⟨addr1, sz1⟩
    cases hW2 : writeMemRange v s with
    | none => simp [hW2, InMemRange] at hInW2
    | some p2 =>
      rcases p2 with ⟨addr2, sz2⟩
      simp only [hW1, InMemRange] at hInW1
      simp only [hW2, InMemRange] at hInW2
      have hParts := (indep_iff_parts u v).mp hInd
      have hMemNoAlias := hParts.2.2.2.2.2.2.2.2.2.2.2
      have hSpec1 := writeMemRange_spec u s addr1 sz1 hW1
      have hSpec2 := writeMemRange_spec v s addr2 sz2 hW2
      have hDisj := memAliases_false_implies_rbp_disjoint (descOf u).mem (descOf v).mem
        hMemNoAlias hSpec1.1 (by simp [hSpec2.1])
      rcases hDisj with ⟨hRbpU, hRbpV, hOffDisj⟩
      rcases hSpec1.2 hRbpU with ⟨rfl, rfl⟩
      rcases hSpec2.2 hRbpV with ⟨rfl, rfl⟩
      rcases hOffDisj with hLe | hLe <;> omega

/-- Helper: `writeMemRange u s1 = writeMemRange u s2` whenever `s1` and `s2` agree on `readGpr u`. -/
private theorem writeMemRange_congr (u : X64Inst) (s1 s2 : X64State)
    (hG : ∀ r ∈ (descOf u).readGpr, s1.gpr r = s2.gpr r) :
    writeMemRange u s1 = writeMemRange u s2 := by
  cases u with
  | storeGpr base src disp sz =>
    simp only [writeMemRange]
    rw [hG base (by simp [descOf])]
  | storeXmm base src disp sz =>
    simp only [writeMemRange]
    rw [hG base (by simp [descOf])]
  | _ => rfl

/-- Helper: `readMemRange u s1 = readMemRange u s2` whenever `s1` and `s2` agree on `readGpr u`. -/
private theorem readMemRange_congr (u : X64Inst) (s1 s2 : X64State)
    (hG : ∀ r ∈ (descOf u).readGpr, s1.gpr r = s2.gpr r) :
    readMemRange u s1 = readMemRange u s2 := by
  cases u with
  | loadGpr dst base disp sz =>
    simp only [readMemRange]
    rw [hG base (by simp [descOf])]
  | loadXmm dst base disp sz =>
    simp only [readMemRange]
    rw [hG base (by simp [descOf])]
  | _ => rfl

/-- Read-set congruence (GPR): if `s1` and `s2` agree on all inputs read by `u`,
    then `eval u s1` and `eval u s2` write the exact same value to every `r ∈ writeGpr u`. -/
private theorem eval_gpr_write_congr (u : X64Inst) (s1 s2 : X64State)
    (hG : ∀ r ∈ (descOf u).readGpr, s1.gpr r = s2.gpr r)
    (hF : (descOf u).readFlags = true → s1.rflags = s2.rflags)
    (hM : ∀ a, InMemRange (readMemRange u s1) a → s1.mem a = s2.mem a)
    (r : Fin 16) (hW : r ∈ (descOf u).writeGpr) :
    (eval u s1).gpr r = (eval u s2).gpr r := by
  cases u with
  | movRR dst src =>
    have hEq : r = dst := by simpa [descOf] using hW
    subst hEq; simp only [eval, updReg_eq]; exact hG src (by simp [descOf])
  | movImm dst imm =>
    have hEq : r = dst := by simpa [descOf] using hW
    subst hEq; simp [eval, updReg_eq]
  | leaMem dst base disp =>
    have hEq : r = dst := by simpa [descOf] using hW
    subst hEq; simp only [eval, updReg_eq]; rw [hG base (by simp [descOf])]
  | addRR dst src =>
    have hEq : r = dst := by simpa [descOf] using hW
    subst hEq; simp only [eval, updReg_eq]
    rw [hG r (by simp [descOf]), hG src (by simp [descOf])]
  | addRI dst imm =>
    have hEq : r = dst := by simpa [descOf] using hW
    subst hEq; simp only [eval, updReg_eq]; rw [hG r (by simp [descOf])]
  | subRR dst src =>
    have hEq : r = dst := by simpa [descOf] using hW
    subst hEq; simp only [eval, updReg_eq]
    rw [hG r (by simp [descOf]), hG src (by simp [descOf])]
  | subRI dst imm =>
    have hEq : r = dst := by simpa [descOf] using hW
    subst hEq; simp only [eval, updReg_eq]; rw [hG r (by simp [descOf])]
  | andRR dst src =>
    have hEq : r = dst := by simpa [descOf] using hW
    subst hEq; simp only [eval, updReg_eq]
    rw [hG r (by simp [descOf]), hG src (by simp [descOf])]
  | andRI dst imm =>
    have hEq : r = dst := by simpa [descOf] using hW
    subst hEq; simp only [eval, updReg_eq]; rw [hG r (by simp [descOf])]
  | xorRR dst src =>
    have hEq : r = dst := by simpa [descOf] using hW
    subst hEq; simp only [eval, updReg_eq]
    cases hDs : (r == src) with
    | true => simp
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [hG r (by simp [descOf, hDs]), hG src (by simp [descOf, hDs])]
  | imulRR dst src =>
    have hEq : r = dst := by simpa [descOf] using hW
    subst hEq; simp only [eval, updReg_eq]
    rw [hG r (by simp [descOf]), hG src (by simp [descOf])]
  | setCC cc dst =>
    have hEq : r = dst := by simpa [descOf] using hW
    subst hEq; simp only [eval, updReg_eq]; rw [hF (by simp [descOf])]
  | cmovCC cc dst src =>
    have hEq : r = dst := by simpa [descOf] using hW
    subst hEq; simp only [eval, updReg_eq]
    rw [hF (by simp [descOf]), hG r (by simp [descOf]), hG src (by simp [descOf])]
  | loadGpr dst base disp sz =>
    have hEq : r = dst := by simpa [descOf] using hW
    subst hEq; simp only [eval, updReg_eq]
    rw [← hG base (by simp [descOf])]
    exact readSpan_congr s1.mem s2.mem (s1.gpr base + disp) sz
      (fun a hLo hHi => hM a (by simp [readMemRange, InMemRange, hLo, hHi]))
  | _ => simp [descOf] at hW

/-- Read-set congruence (XMM): if `s1` and `s2` agree on all inputs read by `u`,
    then `eval u s1` and `eval u s2` write the exact same value to every `x ∈ writeXmm u`. -/
private theorem eval_xmm_write_congr (u : X64Inst) (s1 s2 : X64State)
    (hG : ∀ r ∈ (descOf u).readGpr, s1.gpr r = s2.gpr r)
    (hX : ∀ x ∈ (descOf u).readXmm, s1.xmm x = s2.xmm x)
    (hM : ∀ a, InMemRange (readMemRange u s1) a → s1.mem a = s2.mem a)
    (x : Fin 16) (hW : x ∈ (descOf u).writeXmm) :
    (eval u s1).xmm x = (eval u s2).xmm x := by
  cases u with
  | movsdRR dst src =>
    have hEq : x = dst := by simpa [descOf] using hW
    subst hEq; simp only [eval, updReg_eq]; exact hX src (by simp [descOf])
  | addsdRR dst src =>
    have hEq : x = dst := by simpa [descOf] using hW
    subst hEq; simp only [eval, updReg_eq]
    rw [hX x (by simp [descOf]), hX src (by simp [descOf])]
  | loadXmm dst base disp sz =>
    have hEq : x = dst := by simpa [descOf] using hW
    subst hEq; simp only [eval, updReg_eq]
    rw [← hG base (by simp [descOf])]
    exact readSpan_congr s1.mem s2.mem (s1.gpr base + disp) sz
      (fun a hLo hHi => hM a (by simp [readMemRange, InMemRange, hLo, hHi]))
  | _ => simp [descOf] at hW

/-- Read-set congruence (RFLAGS): if `s1` and `s2` agree on all inputs read by `u`,
    then `eval u s1` and `eval u s2` write the exact same `rflags` when `writeFlags = true`. -/
private theorem eval_rflags_write_congr (u : X64Inst) (s1 s2 : X64State)
    (hG : ∀ r ∈ (descOf u).readGpr, s1.gpr r = s2.gpr r)
    (hX : ∀ x ∈ (descOf u).readXmm, s1.xmm x = s2.xmm x)
    (hW : (descOf u).writeFlags = true) :
    (eval u s1).rflags = (eval u s2).rflags := by
  cases u with
  | addRR dst src =>
    simp only [eval]; rw [hG dst (by simp [descOf]), hG src (by simp [descOf])]
  | addRI dst imm =>
    simp only [eval]; rw [hG dst (by simp [descOf])]
  | subRR dst src =>
    simp only [eval]; rw [hG dst (by simp [descOf]), hG src (by simp [descOf])]
  | subRI dst imm =>
    simp only [eval]; rw [hG dst (by simp [descOf])]
  | andRR dst src =>
    simp only [eval]; rw [hG dst (by simp [descOf]), hG src (by simp [descOf])]
  | andRI dst imm =>
    simp only [eval]; rw [hG dst (by simp [descOf])]
  | xorRR dst src =>
    simp only [eval]
    cases hDs : (dst == src) with
    | true => simp
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [hG dst (by simp [descOf, hDs]), hG src (by simp [descOf, hDs])]
  | imulRR dst src =>
    simp only [eval]; rw [hG dst (by simp [descOf]), hG src (by simp [descOf])]
  | cmpRR lhs rhs =>
    simp only [eval]; rw [hG lhs (by simp [descOf]), hG rhs (by simp [descOf])]
  | cmpRI lhs imm =>
    simp only [eval]; rw [hG lhs (by simp [descOf])]
  | testRR lhs rhs =>
    simp only [eval]; rw [hG lhs (by simp [descOf]), hG rhs (by simp [descOf])]
  | ucomisd lhs rhs =>
    simp only [eval]; rw [hX lhs (by simp [descOf]), hX rhs (by simp [descOf])]
  | _ => simp [descOf] at hW

/-- Read-set congruence (Memory): if `s1` and `s2` agree on `readGpr u` and `readXmm u`,
    then `eval u s1` and `eval u s2` write the exact same byte at every `a ∈ writeMemRange u s1`. -/
private theorem eval_mem_write_congr (u : X64Inst) (s1 s2 : X64State)
    (hG : ∀ r ∈ (descOf u).readGpr, s1.gpr r = s2.gpr r)
    (hX : ∀ x ∈ (descOf u).readXmm, s1.xmm x = s2.xmm x)
    (a : Int) (hW : InMemRange (writeMemRange u s1) a) :
    (eval u s1).mem a = (eval u s2).mem a := by
  cases u with
  | storeGpr base src disp sz =>
    simp only [writeMemRange, InMemRange] at hW
    simp only [eval, writeSpan]
    have hBase := hG base (by simp [descOf])
    have hSrc := hG src (by simp [descOf])
    rw [← hBase, ← hSrc]
    simp [hW]
  | storeXmm base src disp sz =>
    simp only [writeMemRange, InMemRange] at hW
    simp only [eval, writeSpan]
    have hBase := hG base (by simp [descOf])
    have hSrc := hX src (by simp [descOf])
    rw [← hBase, ← hSrc]
    simp [hW]
  | _ => simp [writeMemRange, InMemRange] at hW

/-- **Theorem 2 (`indep_commutes`)**:
    For any two independent x86-64 instructions `u, v` (no barrier, no RAW/WAR/WAW on
    GPR, XMM, or `RFLAGS`, and non-aliasing memory), executing `u` and `v` in either
    order yields the EXACT same architectural `X64State`! -/
theorem indep_commutes (u v : X64Inst) (s : X64State) (hInd : Indep u v) :
    eval u (eval v s) = eval v (eval u s) := by
  have hUV := (indep_iff_parts u v).mp hInd
  rcases hUV with ⟨_, _, hRawG, hWarG, hWawG, hRawX, hWarX, hWawX, hRawF, hWarF, hWawF, _⟩
  have hIndVU : Indep v u := (indep_symm u v).mp hInd
  -- `eval v s` agrees with `s` on all inputs read by `u`
  have hU_G : ∀ r ∈ (descOf u).readGpr, (eval v s).gpr r = s.gpr r :=
    fun r hr => eval_gpr_outside v s r (fun hw => hWarG r hr hw)
  have hU_X : ∀ x ∈ (descOf u).readXmm, (eval v s).xmm x = s.xmm x :=
    fun x hx => eval_xmm_outside v s x (fun hw => hWarX x hx hw)
  have hU_F : (descOf u).readFlags = true → (eval v s).rflags = s.rflags :=
    fun hf => eval_rflags_outside v s (hWarF hf)
  have hU_M : ∀ a, InMemRange (readMemRange u (eval v s)) a → (eval v s).mem a = s.mem a := by
    intro a ha
    rw [readMemRange_congr u (eval v s) s hU_G] at ha
    exact eval_mem_outside v s a (indep_write_read_mem_disjoint v u s hIndVU a ha)
  -- `eval u s` agrees with `s` on all inputs read by `v`
  have hV_G : ∀ r ∈ (descOf v).readGpr, (eval u s).gpr r = s.gpr r :=
    fun r hr => eval_gpr_outside u s r (fun hw => hRawG r hw hr)
  have hV_X : ∀ x ∈ (descOf v).readXmm, (eval u s).xmm x = s.xmm x :=
    fun x hx => eval_xmm_outside u s x (fun hw => hRawX x hw hx)
  have hV_F : (descOf v).readFlags = true → (eval u s).rflags = s.rflags := by
    intro hf
    cases hu : (descOf u).writeFlags with
    | false => exact eval_rflags_outside u s hu
    | true =>
      have := hRawF hu
      simp_all
  have hV_M : ∀ a, InMemRange (readMemRange v (eval u s)) a → (eval u s).mem a = s.mem a := by
    intro a ha
    rw [readMemRange_congr v (eval u s) s hV_G] at ha
    exact eval_mem_outside u s a (indep_write_read_mem_disjoint u v s hInd a ha)
  -- 1. GPR equality
  have hGprEq : (eval u (eval v s)).gpr = (eval v (eval u s)).gpr := by
    funext r
    by_cases hwu : r ∈ (descOf u).writeGpr
    · have hNotWv : r ∉ (descOf v).writeGpr := hWawG r hwu
      rw [eval_gpr_write_congr u (eval v s) s hU_G hU_F hU_M r hwu]
      rw [eval_gpr_outside v (eval u s) r hNotWv]
    · rw [eval_gpr_outside u (eval v s) r hwu]
      by_cases hwv : r ∈ (descOf v).writeGpr
      · rw [eval_gpr_write_congr v (eval u s) s hV_G hV_F hV_M r hwv]
      · rw [eval_gpr_outside v (eval u s) r hwv, eval_gpr_outside v s r hwv,
            eval_gpr_outside u s r hwu]
  -- 2. XMM equality
  have hXmmEq : (eval u (eval v s)).xmm = (eval v (eval u s)).xmm := by
    funext x
    by_cases hwu : x ∈ (descOf u).writeXmm
    · have hNotWv : x ∉ (descOf v).writeXmm := hWawX x hwu
      rw [eval_xmm_write_congr u (eval v s) s hU_G hU_X hU_M x hwu]
      rw [eval_xmm_outside v (eval u s) x hNotWv]
    · rw [eval_xmm_outside u (eval v s) x hwu]
      by_cases hwv : x ∈ (descOf v).writeXmm
      · rw [eval_xmm_write_congr v (eval u s) s hV_G hV_X hV_M x hwv]
      · rw [eval_xmm_outside v (eval u s) x hwv, eval_xmm_outside v s x hwv,
            eval_xmm_outside u s x hwu]
  -- 3. RFLAGS equality
  have hFlagsEq : (eval u (eval v s)).rflags = (eval v (eval u s)).rflags := by
    cases hwu : (descOf u).writeFlags with
    | true =>
      have hNotWv : (descOf v).writeFlags = false := hWawF hwu
      rw [eval_rflags_write_congr u (eval v s) s hU_G hU_X hwu]
      rw [eval_rflags_outside v (eval u s) hNotWv]
    | false =>
      rw [eval_rflags_outside u (eval v s) hwu]
      cases hwv : (descOf v).writeFlags with
      | true =>
        rw [eval_rflags_write_congr v (eval u s) s hV_G hV_X hwv]
      | false =>
        rw [eval_rflags_outside v (eval u s) hwv, eval_rflags_outside v s hwv,
            eval_rflags_outside u s hwu]
  -- 4. Memory equality
  have hWRangeU : writeMemRange u (eval v s) = writeMemRange u s :=
    writeMemRange_congr u (eval v s) s hU_G
  have hWRangeV : writeMemRange v (eval u s) = writeMemRange v s :=
    writeMemRange_congr v (eval u s) s hV_G
  have hMemEq : (eval u (eval v s)).mem = (eval v (eval u s)).mem := by
    funext a
    by_cases hwu : InMemRange (writeMemRange u s) a
    · have hNotWv : ¬ InMemRange (writeMemRange v s) a :=
        indep_write_write_mem_disjoint v u s hIndVU a hwu
      have hwu' : InMemRange (writeMemRange u (eval v s)) a := by rw [hWRangeU]; exact hwu
      have hNotWv' : ¬ InMemRange (writeMemRange v (eval u s)) a := by rw [hWRangeV]; exact hNotWv
      rw [eval_mem_write_congr u (eval v s) s hU_G hU_X a hwu']
      rw [eval_mem_outside v (eval u s) a hNotWv']
    · have hwu' : ¬ InMemRange (writeMemRange u (eval v s)) a := by rw [hWRangeU]; exact hwu
      rw [eval_mem_outside u (eval v s) a hwu']
      by_cases hwv : InMemRange (writeMemRange v s) a
      · have hwv' : InMemRange (writeMemRange v (eval u s)) a := by rw [hWRangeV]; exact hwv
        rw [eval_mem_write_congr v (eval u s) s hV_G hV_X a hwv']
      · have hwv' : ¬ InMemRange (writeMemRange v (eval u s)) a := by rw [hWRangeV]; exact hwv
        rw [eval_mem_outside v (eval u s) a hwv', eval_mem_outside v s a hwv,
            eval_mem_outside u s a hwu]
  cases hL : eval u (eval v s) with | mk gL xL fL mL =>
  cases hR : eval v (eval u s) with | mk gR xR fR mR =>
  rw [hL, hR] at hGprEq hXmmEq hFlagsEq hMemEq
  simp only [X64State.mk.injEq]
  exact ⟨hGprEq, hXmmEq, hFlagsEq, hMemEq⟩

/--
info: 'ZedVerify.X64SchedTailcallSound.indep_commutes' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.X64SchedTailcallSound.indep_commutes

/-- **Theorem 3 (`disjoint_rbp_stores_commute`)**:
    Any two disjoint fixed-frame `[rbp + off1 .. off1 + sz1)` and
    `[rbp + off2 .. off2 + sz2)` stack stores (GPR or XMM, arbitrary widths `sz1, sz2`)
    are independent and commute on every `X64State`! -/
theorem disjoint_rbp_stores_commute
    (src1 src2 : Fin 16) (off1 off2 : Int) (sz1 sz2 : Nat)
    (hDisj : rbpSpansDisjoint off1 sz1 off2 sz2) (s : X64State) :
    let u := X64Inst.storeGpr REG_RBP src1 off1 sz1
    let v := X64Inst.storeGpr REG_RBP src2 off2 sz2
    let ux := X64Inst.storeXmm REG_RBP src1 off1 sz1
    let vx := X64Inst.storeXmm REG_RBP src2 off2 sz2
    Indep u v ∧ eval u (eval v s) = eval v (eval u s) ∧
    Indep ux v ∧ eval ux (eval v s) = eval v (eval ux s) ∧
    Indep ux vx ∧ eval ux (eval vx s) = eval vx (eval ux s) := by
  have hDec : decide (off1 + (sz1 : Int) ≤ off2 ∨ off2 + (sz2 : Int) ≤ off1) = true :=
    decide_eq_true hDisj
  have h1 : Indep (X64Inst.storeGpr REG_RBP src1 off1 sz1)
                  (X64Inst.storeGpr REG_RBP src2 off2 sz2) := by
    simp [Indep, depLatency, descOf, listOverlaps, memAliases, hDec]
  have h2 : Indep (X64Inst.storeXmm REG_RBP src1 off1 sz1)
                  (X64Inst.storeGpr REG_RBP src2 off2 sz2) := by
    simp [Indep, depLatency, descOf, listOverlaps, memAliases, hDec]
  have h3 : Indep (X64Inst.storeXmm REG_RBP src1 off1 sz1)
                  (X64Inst.storeXmm REG_RBP src2 off2 sz2) := by
    simp [Indep, depLatency, descOf, listOverlaps, memAliases, hDec]
  exact ⟨h1, indep_commutes _ _ s h1, h2, indep_commutes _ _ s h2, h3, indep_commutes _ _ s h3⟩

/--
info: 'ZedVerify.X64SchedTailcallSound.disjoint_rbp_stores_commute' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.X64SchedTailcallSound.disjoint_rbp_stores_commute

/-- **Theorem 4 (`disjoint_rbp_store_load_commute`)**:
    Any fixed-frame store `[rbp + off1 .. off1 + sz1)` and disjoint fixed-frame load
    `[rbp + off2 .. off2 + sz2)` (`dst ≠ src`, `dst ≠ rbp`, `dst ≠ rsp`) are independent
    and commute on every `X64State` (both GPR and XMM)! -/
theorem disjoint_rbp_store_load_commute
    (src dst : Fin 16) (off1 off2 : Int) (sz1 sz2 : Nat)
    (hDisj : rbpSpansDisjoint off1 sz1 off2 sz2)
    (hDstNeSrc : dst ≠ src)
    (hDstNeRbp : dst ≠ REG_RBP)
    (hDstNeRsp : dst ≠ REG_RSP)
    (s : X64State) :
    let stG := X64Inst.storeGpr REG_RBP src off1 sz1
    let ldG := X64Inst.loadGpr dst REG_RBP off2 sz2
    let ldX := X64Inst.loadXmm dst REG_RBP off2 sz2
    Indep stG ldG ∧ eval stG (eval ldG s) = eval ldG (eval stG s) ∧
    Indep stG ldX ∧ eval stG (eval ldX s) = eval ldX (eval stG s) := by
  have hDec : decide (off1 + (sz1 : Int) ≤ off2 ∨ off2 + (sz2 : Int) ≤ off1) = true :=
    decide_eq_true hDisj
  have h1 : Indep (X64Inst.storeGpr REG_RBP src off1 sz1)
                  (X64Inst.loadGpr dst REG_RBP off2 sz2) := by
    rw [indep_iff_parts]
    refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [descOf, writesFrameOrStack]
      exact ⟨Ne.symm hDstNeRbp, Ne.symm hDstNeRsp⟩
    · simp [descOf]
    · intro r hr hw
      simp only [descOf, List.mem_cons, List.not_mem_nil, or_false] at hr hw
      subst hw
      rcases hr with hEq | hEq
      · exact hDstNeRbp hEq
      · exact hDstNeSrc hEq
    · simp [descOf]
    · simp [descOf]
    · simp [descOf]
    · simp [descOf]
    · simp [descOf]
    · simp [descOf]
    · simp [descOf]
    · simp [descOf, memAliases, hDec]
  have h2 : Indep (X64Inst.storeGpr REG_RBP src off1 sz1)
                  (X64Inst.loadXmm dst REG_RBP off2 sz2) := by
    simp [Indep, depLatency, descOf, listOverlaps, memAliases, hDec]
  exact ⟨h1, indep_commutes _ _ s h1, h2, indep_commutes _ _ s h2⟩

/--
info: 'ZedVerify.X64SchedTailcallSound.disjoint_rbp_store_load_commute' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.X64SchedTailcallSound.disjoint_rbp_store_load_commute

/-- Applies an index permutation `π` to a basic block `bb`. -/
def applyPerm (bb : List X64Inst) (π : List Nat) : List X64Inst :=
  π.map (fun idx => bb.getD idx .nop)

/-- Exact DAG order invariant for a permutation `π` of `bb`:
    whenever `π` places original index `j = π[q]` after `i = π[p]` (`p < q`, `j < i`),
    instructions `bb[j]` and `bb[i]` must be independent (`depLatency = 0`). -/
def RespectsDag (bb : List X64Inst) (π : List Nat) : Prop :=
  ∀ (p q : Nat) (hp : p < π.length) (hq : q < π.length),
    p < q → π[q] < π[p] →
    Indep (bb.getD π[q] .nop) (bb.getD π[p] .nop)

/-- Helper: hoisting an instruction `u` left across a prefix `pre` of instructions
    that are all independent of `u` preserves `evalSeq`. -/
private theorem evalSeq_hoist_indep (pre : List X64Inst) (u : X64Inst) (s : X64State)
    (hInd : ∀ x ∈ pre, Indep x u) :
    evalSeq s (pre ++ [u]) = evalSeq (eval u s) pre := by
  induction pre generalizing s with
  | nil => rfl
  | cons x rest ih =>
    have hx : Indep x u := hInd x (List.mem_cons_self ..)
    have hRest : ∀ y ∈ rest, Indep y u := fun y hy => hInd y (List.mem_cons_of_mem x hy)
    simp only [List.cons_append, evalSeq, List.foldl_cons]
    change evalSeq (eval x s) (rest ++ [u]) = evalSeq (eval x (eval u s)) rest
    rw [ih (eval x s) hRest]
    rw [indep_commutes u x s ((indep_symm x u).mp hx)]

/-- Helper: tagged-stream DAG permutation soundness proved directly by induction on `ys`. -/
private theorem tagged_dag_perm_equiv (ys : List (Nat × X64Inst)) :
    ∀ (xs : List (Nat × X64Inst)) (s : X64State),
      ys.Perm xs →
      xs.Pairwise (fun a b => a.1 < b.1) →
      (∀ (p q : Nat) (hp : p < ys.length) (hq : q < ys.length),
        p < q → ys[q].1 < ys[p].1 → Indep ys[q].2 ys[p].2) →
      evalSeq s (ys.map Prod.snd) = evalSeq s (xs.map Prod.snd) := by
  induction ys with
  | nil =>
    intro xs s hPerm _ _
    have hNil : [] = xs := List.Perm.nil_eq hPerm
    subst hNil; rfl
  | cons hd rest ih =>
    intro xs s hPerm hSorted hDag
    rcases hd with ⟨k, u⟩
    have hMem : (k, u) ∈ xs := hPerm.mem_iff.mp (List.mem_cons_self ..)
    rcases List.append_of_mem hMem with ⟨pre, post, rfl⟩
    -- Extract pairwise invariants on `pre` and `pre ++ post`
    have hPairApp := List.pairwise_append.mp hSorted
    have hPreLt : ∀ x ∈ pre, x.1 < k := by
      intro x hx
      exact hPairApp.2.2 x hx (k, u) (List.mem_cons_self ..)
    have hSortedRem : (pre ++ post).Pairwise (fun a b => a.1 < b.1) := by
      rw [List.pairwise_append]
      refine ⟨hPairApp.1, (List.pairwise_cons.mp hPairApp.2.1).2, ?_⟩
      intro a ha b hb
      exact hPairApp.2.2 a ha b (List.mem_cons_of_mem (k, u) hb)
    -- Derive `rest.Perm (pre ++ post)`
    have hPermRem : rest.Perm (pre ++ post) := by
      have hMid : (pre ++ (k, u) :: post).Perm ((k, u) :: (pre ++ post)) := List.perm_middle
      exact (List.perm_cons (k, u)).mp (hPerm.trans hMid)
    -- Every element of `pre` appears in `rest` after `(k, u)` with smaller index -> Indep!
    have hIndPre : ∀ x ∈ pre.map Prod.snd, Indep x u := by
      intro x hx
      rcases List.mem_map.mp hx with ⟨⟨j, inst⟩, hMemPre, rfl⟩
      have hInRest : (j, inst) ∈ rest :=
        hPermRem.mem_iff.mpr (List.mem_append_left post hMemPre)
      rcases List.mem_iff_getElem.mp hInRest with ⟨idx, hIdxLt, hGet⟩
      have hLtK : j < k := hPreLt (j, inst) hMemPre
      have hDagUse := hDag 0 (idx + 1) (by simp) (by simp; omega) (by omega)
      simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hDagUse
      rw [hGet] at hDagUse
      exact hDagUse hLtK
    -- Shift DAG invariant to `rest`
    have hDagRest : ∀ (p q : Nat) (hp : p < rest.length) (hq : q < rest.length),
        p < q → rest[q].1 < rest[p].1 → Indep rest[q].2 rest[p].2 := by
      intro p q hp hq hpq hLt
      have hD := hDag (p + 1) (q + 1) (by simp; omega) (by simp; omega) (by omega)
      simp only [List.getElem_cons_succ] at hD
      exact hD hLt
    -- Combine IH on `rest` with hoisting `u` across `pre`
    simp only [List.map_cons, evalSeq, List.foldl_cons]
    change evalSeq (eval u s) (rest.map Prod.snd) =
           evalSeq s ((pre ++ (k, u) :: post).map Prod.snd)
    rw [ih (pre ++ post) (eval u s) hPermRem hSortedRem hDagRest]
    simp only [List.map_append, List.map_cons, evalSeq, List.foldl_append, List.foldl_cons]
    have hHoist := evalSeq_hoist_indep (pre.map Prod.snd) u s hIndPre
    simp only [evalSeq, List.foldl_append, List.foldl_cons, List.foldl_nil] at hHoist
    rw [hHoist]

/-- Helper: `List.range n` is strictly increasing (`Pairwise (· < ·)`). -/
private theorem range_pairwise_lt (n : Nat) : (List.range n).Pairwise (· < ·) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.pairwise_append]
    refine ⟨ih, by simp, ?_⟩
    intro a ha b hb
    simp only [List.mem_range] at ha
    simp only [List.mem_singleton] at hb
    omega

/-- Helper: mapping `fun i => (i, bb.getD i .nop)` over `List.range bb.length` recovers `bb`. -/
private theorem map_range_getD (bb : List X64Inst) :
    ((List.range bb.length).map (fun i => (i, bb.getD i .nop))).map Prod.snd = bb := by
  apply List.ext_getElem
  · simp
  · intro i hi1 hi2
    simp only [List.getElem_map, List.getElem_range]
    simp [List.getD, hi2]

/-- **Theorem 5 (`sched_dag_perm_equiv`)**:
    ANY topological permutation `π` of `[0 ..< bb.length]` respecting the exact
    RAW/WAR/WAW + `RFLAGS` + conservative memory + barrier dependency DAG produces
    the EXACT same final architectural `X64State` as original program order! -/
theorem sched_dag_perm_equiv (bb : List X64Inst) (π : List Nat) (s : X64State)
    (hPerm : π.Perm (List.range bb.length))
    (hDag : RespectsDag bb π) :
    evalSeq s (applyPerm bb π) = evalSeq s bb := by
  let f : Nat → Nat × X64Inst := fun i => (i, bb.getD i .nop)
  let xs := (List.range bb.length).map f
  let ys := π.map f
  have hPermXY : ys.Perm xs := hPerm.map f
  have hSorted : xs.Pairwise (fun a b => a.1 < b.1) := by
    rw [List.pairwise_map]
    exact range_pairwise_lt bb.length
  have hDagXY : ∀ (p q : Nat) (hp : p < ys.length) (hq : q < ys.length),
      p < q → ys[q].1 < ys[p].1 → Indep ys[q].2 ys[p].2 := by
    intro p q hp hq hpq hLt
    simp only [ys, List.length_map] at hp hq
    simp only [ys, f, List.getElem_map] at hLt ⊢
    exact hDag p q hp hq hpq hLt
  have hEq := tagged_dag_perm_equiv ys xs s hPermXY hSorted hDagXY
  have hL : ys.map Prod.snd = applyPerm bb π := by
    simp [ys, f, applyPerm, List.map_map, Function.comp_def]
  have hR : xs.map Prod.snd = bb := map_range_getD bb
  rw [hL, hR] at hEq
  exact hEq

/--
info: 'ZedVerify.X64SchedTailcallSound.sched_dag_perm_equiv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.X64SchedTailcallSound.sched_dag_perm_equiv

/-- Kahn / list-scheduler ready-queue invariant matching `schedule_window` in
    `zed/backend/x64_full/x64_inst_sched.zed`:
    `π` is a permutation of `[0 ..< bb.length]` where every emitted node `u = π[t]`
    has `indeg[u] = 0` at emission step `t` (all earlier DAG predecessors `j < u` with
    `depLatency bb[j] bb[u] > 0` were already emitted at some step `k < t`). -/
def ListSchedValid (bb : List X64Inst) (π : List Nat) : Prop :=
  π.Perm (List.range bb.length) ∧
  ∀ (t : Nat) (ht : t < π.length) (j : Nat),
    j < π[t] →
    depLatency (bb.getD j .nop) (bb.getD π[t] .nop) > 0 →
    ∃ (k : Nat) (hk : k < t), π[k]'(Nat.lt_trans hk ht) = j

/-- Helper: elements at distinct indices of a `Nodup` list are distinct. -/
private theorem nodup_getElem_inj {α : Type} :
    ∀ (l : List α), l.Nodup →
      ∀ (i j : Nat) (hi : i < l.length) (hj : j < l.length),
        l[i] = l[j] → i = j := by
  intro l
  induction l with
  | nil => intro _ i _ hi; cases hi
  | cons a rest ih =>
    intro hNd i j hi hj hEq
    rw [List.nodup_cons] at hNd
    cases i with
    | zero =>
      cases j with
      | zero => rfl
      | succ j' =>
        simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hEq
        exact False.elim (hNd.1 (hEq ▸ List.getElem_mem _))
    | succ i' =>
      cases j with
      | zero =>
        simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hEq
        exact False.elim (hNd.1 (hEq.symm ▸ List.getElem_mem _))
      | succ j' =>
        simp only [List.getElem_cons_succ] at hEq
        exact congrArg Nat.succ (ih hNd.2 i' j' (by simpa using hi) (by simpa using hj) hEq)

/-- **Theorem 6 (`list_sched_valid_preserves_state`)**:
    Every schedule emitted by a Kahn/ready-queue list scheduler (`ListSchedValid bb π`)
    respects the exact dependency DAG (`RespectsDag bb π`) and preserves the EXACT
    final architectural `X64State`! -/
theorem list_sched_valid_preserves_state (bb : List X64Inst) (π : List Nat) (s : X64State)
    (hValid : ListSchedValid bb π) :
    RespectsDag bb π ∧ evalSeq s (applyPerm bb π) = evalSeq s bb := by
  rcases hValid with ⟨hPerm, hReady⟩
  have hNodup : π.Nodup := hPerm.nodup_iff.mpr List.nodup_range
  have hDag : RespectsDag bb π := by
    intro p q hp hq hpq hLt
    unfold Indep
    cases hDep : depLatency (bb.getD π[q] .nop) (bb.getD π[p] .nop) with
    | zero => rfl
    | succ d =>
      have hPos : depLatency (bb.getD π[q] .nop) (bb.getD π[p] .nop) > 0 := by omega
      rcases hReady p hp π[q] hLt hPos with ⟨k, hk, hEq⟩
      have hKeqQ : k = q := nodup_getElem_inj π hNodup k q (Nat.lt_trans hk hp) hq hEq
      omega
  exact ⟨hDag, sched_dag_perm_equiv bb π s hPerm hDag⟩

/--
info: 'ZedVerify.X64SchedTailcallSound.list_sched_valid_preserves_state' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.X64SchedTailcallSound.list_sched_valid_preserves_state

/-- One encoded x86-64 instruction with its exact canonical machine-code byte length. -/
structure EncInst where
  inst    : X64Inst
  byteLen : Nat
  deriving DecidableEq, Repr

/-- Partition segment produced by `schedule_inst_indices` in `x64_inst_sched.zed`:
    either a barrier-free schedulable span or a pinned barrier instruction (relocation,
    branch, call, frame/stack op, `ret`, or branch-target leader boundary). -/
inductive SchedSegment where
  | span   (insts : List EncInst) (perm : List Nat)
  | pinned (inst : EncInst)
  deriving DecidableEq, Repr

/-- Original instruction list of a `SchedSegment`. -/
def SchedSegment.origInsts : SchedSegment → List EncInst
  | .span insts _ => insts
  | .pinned inst  => [inst]

/-- Scheduled instruction list of a `SchedSegment` (pinned barriers remain fixed;
    spans are permuted strictly within their intra-block bounds). -/
def SchedSegment.schedInsts : SchedSegment → List EncInst
  | .span insts perm => perm.map (fun i => insts.getD i { inst := .nop, byteLen := 0 })
  | .pinned inst     => [inst]

/-- Validity of a `SchedSegment`: every schedulable span carries a valid permutation
    of `[0 ..< insts.length]`. -/
def SchedSegment.Valid : SchedSegment → Prop
  | .span insts perm => perm.Perm (List.range insts.length)
  | .pinned _        => True

/-- Total encoded byte length of a list of `EncInst`. -/
def totalBytes (xs : List EncInst) : Nat :=
  (xs.map EncInst.byteLen).sum

/-- Helper: any permutation of a `List Nat` preserves `List.sum`. -/
private theorem perm_sum_eq {l1 l2 : List Nat} (h : l1.Perm l2) : l1.sum = l2.sum := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp [ih]
  | swap x y l => simp; omega
  | trans _ _ ih1 ih2 => exact Eq.trans ih1 ih2

/-- Helper: mapping `fun i => xs.getD i d` over `List.range xs.length` recovers `xs`. -/
private theorem map_range_getD_generic {α : Type} (xs : List α) (d : α) :
    (List.range xs.length).map (fun i => xs.getD i d) = xs := by
  apply List.ext_getElem
  · simp
  · intro i _ hi2
    simp [List.getD, hi2]

/-- Helper: flattening segments into original vs scheduled streams. -/
def flattenOrig (segs : List SchedSegment) : List EncInst :=
  (segs.map SchedSegment.origInsts).flatten

def flattenSched (segs : List SchedSegment) : List EncInst :=
  (segs.map SchedSegment.schedInsts).flatten

/-- Helper: `totalBytes` distributes over list append. -/
private theorem totalBytes_append (a b : List EncInst) :
    totalBytes (a ++ b) = totalBytes a + totalBytes b := by
  simp [totalBytes, List.map_append, List.sum_append]

/-- Helper: a valid segment preserves instruction count, exact permutation of elements,
    and exact encoded byte length. -/
private theorem segment_valid_preserves (seg : SchedSegment) (hV : seg.Valid) :
    seg.schedInsts.Perm seg.origInsts ∧
    seg.schedInsts.length = seg.origInsts.length ∧
    totalBytes seg.schedInsts = totalBytes seg.origInsts := by
  cases seg with
  | pinned inst =>
    exact ⟨List.Perm.refl _, rfl, rfl⟩
  | span insts perm =>
    simp only [SchedSegment.Valid] at hV
    have hPerm : (perm.map (fun i => insts.getD i { inst := .nop, byteLen := 0 })).Perm insts := by
      have h1 := hV.map (fun i => insts.getD i { inst := .nop, byteLen := 0 })
      rw [map_range_getD_generic] at h1
      exact h1
    refine ⟨hPerm, hPerm.length_eq, ?_⟩
    exact perm_sum_eq (hPerm.map EncInst.byteLen)

/-- Helper: unfolding lemmas for `flattenOrig` and `flattenSched`. -/
private theorem flattenOrig_cons (s : SchedSegment) (rs : List SchedSegment) :
    flattenOrig (s :: rs) = s.origInsts ++ flattenOrig rs := rfl

private theorem flattenSched_cons (s : SchedSegment) (rs : List SchedSegment) :
    flattenSched (s :: rs) = s.schedInsts ++ flattenSched rs := rfl

private theorem flattenOrig_append (a b : List SchedSegment) :
    flattenOrig (a ++ b) = flattenOrig a ++ flattenOrig b := by
  simp [flattenOrig, List.map_append, List.flatten_append]

private theorem flattenSched_append (a b : List SchedSegment) :
    flattenSched (a ++ b) = flattenSched a ++ flattenSched b := by
  simp [flattenSched, List.map_append, List.flatten_append]

private theorem flattenOrig_pinned (bar : EncInst) :
    flattenOrig [.pinned bar] = [bar] := by
  simp [flattenOrig, SchedSegment.origInsts]

private theorem flattenSched_pinned (bar : EncInst) :
    flattenSched [.pinned bar] = [bar] := by
  simp [flattenSched, SchedSegment.schedInsts]

private theorem flatten_valid_preserves (segs : List SchedSegment)
    (hs : ∀ s ∈ segs, s.Valid) :
    (flattenSched segs).length = (flattenOrig segs).length ∧
    totalBytes (flattenSched segs) = totalBytes (flattenOrig segs) := by
  induction segs with
  | nil => exact ⟨rfl, rfl⟩
  | cons s rs ih =>
    have hHead := segment_valid_preserves s (hs s (List.mem_cons_self ..))
    have hTail := ih (fun x hx => hs x (List.mem_cons_of_mem s hx))
    rw [flattenSched_cons, flattenOrig_cons, List.length_append, List.length_append,
        totalBytes_append, totalBytes_append]
    exact ⟨by omega, by omega⟩

/-- **Theorem 7 (`barrier_pinning_preserves_bounds_and_bytes`)**:
    For ANY partitioned unit `pre ++ [.pinned bar] ++ post` where every segment is
    validly permuted within its own intra-block span:
    1. Every span stays strictly within its intra-block index bounds (`length` preserved);
    2. The pinned barrier `bar` stays at its EXACT original instruction index
       `(flattenOrig pre).length` AND EXACT original byte PC `totalBytes (flattenOrig pre)`;
    3. The total unit byte length is identically preserved! -/
theorem barrier_pinning_preserves_bounds_and_bytes
    (pre post : List SchedSegment) (bar : EncInst)
    (hPre : ∀ seg ∈ pre, seg.Valid)
    (hPost : ∀ seg ∈ post, seg.Valid) :
    let unit := pre ++ ([.pinned bar] ++ post)
    let idx := (flattenOrig pre).length
    (flattenSched pre).length = (flattenOrig pre).length ∧
    totalBytes (flattenSched pre) = totalBytes (flattenOrig pre) ∧
    (flattenSched unit)[idx]'(by
      have hPreEq := (flatten_valid_preserves pre hPre).1
      rw [flattenSched_append, flattenSched_append, flattenSched_pinned]
      simp only [List.length_append, List.length_cons, List.length_nil]
      omega) = bar ∧
    totalBytes (flattenSched unit) = totalBytes (flattenOrig unit) := by
  have hPreEq := flatten_valid_preserves pre hPre
  have hPostEq := flatten_valid_preserves post hPost
  refine ⟨hPreEq.1, hPreEq.2, ?_, ?_⟩
  · -- Pinned barrier sits at exact index `(flattenOrig pre).length`
    simp only [flattenSched_append, flattenSched_pinned]
    rw [List.getElem_append_right (by omega)]
    have hZero : (flattenOrig pre).length - (flattenSched pre).length = 0 := by omega
    simp [hZero]
  · -- Exact total unit byte length preserved
    simp only [flattenSched_append, flattenOrig_append, flattenSched_pinned, flattenOrig_pinned,
               totalBytes_append]
    omega

/--
info: 'ZedVerify.X64SchedTailcallSound.barrier_pinning_preserves_bounds_and_bytes' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.X64SchedTailcallSound.barrier_pinning_preserves_bounds_and_bytes

/-- Top-level scheduler dispatch modeling `schedule_x64_block` in `x64_inst_sched.zed`:
    returns `bb` verbatim whenever `cryptosafe = true`. -/
def scheduleBlock (bb : List X64Inst) (π : List Nat) (cryptosafe : Bool) : List X64Inst :=
  if cryptosafe then bb else applyPerm bb π

/-- **Theorem 8 (`cryptosafe_sched_preserves_stream`)**:
    When `cryptosafe = true`, `scheduleBlock` is the exact identity (preserving both
    instruction order and constant-time execution trace verbatim). -/
theorem cryptosafe_sched_preserves_stream (bb : List X64Inst) (π : List Nat) (s : X64State) :
    scheduleBlock bb π true = bb ∧ evalSeq s (scheduleBlock bb π true) = evalSeq s bb := by
  simp [scheduleBlock]

/--
info: 'ZedVerify.X64SchedTailcallSound.cryptosafe_sched_preserves_stream' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.X64SchedTailcallSound.cryptosafe_sched_preserves_stream


/-! --- Part 1 Negative Controls: Reordering Across Any Hazard Diverges --- -/

/-- Canonical zero-initialized `X64State`. -/
def zeroX64State : X64State :=
  { gpr := fun _ => 0, xmm := fun _ => 0, rflags := 0, mem := fun _ => 0 }

/-- **Negative Control 1a (`neg_raw_hazard_reordering_diverges`)**:
    Reordering across a RAW GPR hazard (`mov rax, 7; add rbx, rax`) violates `Indep`
    (`depLatency > 0`) and diverges on `rbx` (`17 ≠ 10`)! -/
theorem neg_raw_hazard_reordering_diverges :
    let u := X64Inst.movImm REG_RAX 7
    let v := X64Inst.addRR REG_RBX REG_RAX
    let s0 := { zeroX64State with gpr := updReg zeroX64State.gpr REG_RBX 10 }
    ¬ Indep u v ∧
    depLatency u v > 0 ∧
    (evalSeq s0 [u, v]).gpr REG_RBX = 17 ∧
    (evalSeq s0 [v, u]).gpr REG_RBX = 10 ∧
    (evalSeq s0 [u, v]).gpr REG_RBX ≠ (evalSeq s0 [v, u]).gpr REG_RBX := by
  decide

/--
info: 'ZedVerify.X64SchedTailcallSound.neg_raw_hazard_reordering_diverges' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.X64SchedTailcallSound.neg_raw_hazard_reordering_diverges

/-- **Negative Control 1b (`neg_war_hazard_reordering_diverges`)**:
    Reordering across a WAR GPR hazard (`add rbx, rax; mov rax, 99`) violates `Indep`
    (`depLatency > 0`) and diverges on `rbx` (`15 ≠ 109`)! -/
theorem neg_war_hazard_reordering_diverges :
    let u := X64Inst.addRR REG_RBX REG_RAX
    let v := X64Inst.movImm REG_RAX 99
    let s0 := { zeroX64State with
      gpr := updReg (updReg zeroX64State.gpr REG_RAX 5) REG_RBX 10 }
    ¬ Indep u v ∧
    depLatency u v > 0 ∧
    (evalSeq s0 [u, v]).gpr REG_RBX = 15 ∧
    (evalSeq s0 [v, u]).gpr REG_RBX = 109 ∧
    (evalSeq s0 [u, v]).gpr REG_RBX ≠ (evalSeq s0 [v, u]).gpr REG_RBX := by
  decide

/--
info: 'ZedVerify.X64SchedTailcallSound.neg_war_hazard_reordering_diverges' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.X64SchedTailcallSound.neg_war_hazard_reordering_diverges

/-- **Negative Control 1c (`neg_waw_hazard_reordering_diverges`)**:
    Reordering across a WAW GPR hazard (`mov rax, 7; mov rax, 42`) violates `Indep`
    (`depLatency > 0`) and diverges on `rax` (`42 ≠ 7`)! -/
theorem neg_waw_hazard_reordering_diverges :
    let u := X64Inst.movImm REG_RAX 7
    let v := X64Inst.movImm REG_RAX 42
    ¬ Indep u v ∧
    depLatency u v > 0 ∧
    (evalSeq zeroX64State [u, v]).gpr REG_RAX = 42 ∧
    (evalSeq zeroX64State [v, u]).gpr REG_RAX = 7 ∧
    (evalSeq zeroX64State [u, v]).gpr REG_RAX ≠ (evalSeq zeroX64State [v, u]).gpr REG_RAX := by
  decide

/--
info: 'ZedVerify.X64SchedTailcallSound.neg_waw_hazard_reordering_diverges' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.X64SchedTailcallSound.neg_waw_hazard_reordering_diverges

/-- **Negative Control 1d (`neg_rflags_hazard_reordering_diverges`)**:
    Reordering across an `RFLAGS` RAW hazard (`cmp rax, 5; sete rbx`, with `rax = 5`
    and prior `rflags = 99`) violates `Indep` (`depLatency > 0`) and diverges on `rbx`
    (`1 ≠ 0`)! -/
theorem neg_rflags_hazard_reordering_diverges :
    let u := X64Inst.cmpRI REG_RAX 5
    let v := X64Inst.setCC 4 REG_RBX
    let s0 := { zeroX64State with
      gpr := updReg zeroX64State.gpr REG_RAX 5,
      rflags := 99 }
    ¬ Indep u v ∧
    depLatency u v > 0 ∧
    (evalSeq s0 [u, v]).gpr REG_RBX = 1 ∧
    (evalSeq s0 [v, u]).gpr REG_RBX = 0 ∧
    (evalSeq s0 [u, v]).gpr REG_RBX ≠ (evalSeq s0 [v, u]).gpr REG_RBX := by
  decide

/--
info: 'ZedVerify.X64SchedTailcallSound.neg_rflags_hazard_reordering_diverges' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.X64SchedTailcallSound.neg_rflags_hazard_reordering_diverges

/-- **Negative Control 1e (`neg_overlapping_rbp_hazard_reordering_diverges`)**:
    Reordering across overlapping fixed-frame accesses `[rbp - 16 .. rbp - 8)` (8-byte
    store) and `[rbp - 12 .. rbp - 4)` (8-byte load, overlapping on `[-12 .. -8)`)
    triggers `memAliases = true`, violates `Indep`, and diverges on `rbx` (`1 ≠ 0`)! -/
theorem neg_overlapping_rbp_hazard_reordering_diverges :
    let u := X64Inst.storeGpr REG_RBP REG_RAX (-16) 8
    let v := X64Inst.loadGpr REG_RBX REG_RBP (-12) 8
    let s0 := { zeroX64State with
      gpr := updReg (updReg zeroX64State.gpr REG_RBP 1000) REG_RAX (256 ^ 4) }
    memAliases (descOf u).mem (descOf v).mem = true ∧
    ¬ Indep u v ∧
    depLatency u v > 0 ∧
    (evalSeq s0 [u, v]).gpr REG_RBX = 1 ∧
    (evalSeq s0 [v, u]).gpr REG_RBX = 0 ∧
    (evalSeq s0 [u, v]).gpr REG_RBX ≠ (evalSeq s0 [v, u]).gpr REG_RBX := by
  decide

/--
info: 'ZedVerify.X64SchedTailcallSound.neg_overlapping_rbp_hazard_reordering_diverges' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.X64SchedTailcallSound.neg_overlapping_rbp_hazard_reordering_diverges


/-! ============================================================================
    Part 2: Macro-Fusion Pinning & Sibling Tail-Call Soundness
    ============================================================================ -/

/-! --- Part 2A: Macro-Fusion Pinning (`cmp/test/add/sub/and` + `jcc`) --- -/

/-- Exact x86-64 macro-fusible flag-producer predicate matching `is_macro_fusible` in
    `zed/backend/x64_full/x64_inst_sched.zed` (`cmp`/`test`, or `add`/`sub`/`and` not
    targeting `rbp`/`rsp`). -/
def isMacroFusible : X64Inst → Bool
  | .cmpRR _ _   => true
  | .cmpRI _ _   => true
  | .testRR _ _  => true
  | .addRR dst _ => dst != REG_RBP && dst != REG_RSP
  | .addRI dst _ => dst != REG_RBP && dst != REG_RSP
  | .subRR dst _ => dst != REG_RBP && dst != REG_RSP
  | .subRI dst _ => dst != REG_RBP && dst != REG_RSP
  | .andRR dst _ => dst != REG_RBP && dst != REG_RSP
  | .andRI dst _ => dst != REG_RBP && dst != REG_RSP
  | _            => false

/-- Evaluates whether `jcc cc disp` is taken in architectural state `s`. -/
def evalJccTaken (cc : Nat) (s : X64State) : Bool :=
  condHolds cc s.rflags

/-- Schedules a basic block `pre ++ [fusible, jcc]` by permuting only `pre` via `π`
    while pinning `(fusible, jcc)` strictly adjacent at the end of the block, matching
    `schedule_inst_indices` in `zed/backend/x64_full/x64_inst_sched.zed`. -/
def scheduleWithFusionPin (pre : List X64Inst) (π : List Nat)
    (fusible : X64Inst) (cc : Nat) (disp : Int) : List X64Inst :=
  applyPerm pre π ++ [fusible, .jcc cc disp]

/-- **Theorem 9 (`macro_fusible_writes_rflags`)**:
    Every x86-64 macro-fusible instruction (`cmp`/`test`/`add`/`sub`/`and` with
    `dst ≠ rbp, rsp`) writes `RFLAGS` and is not a frame/stack barrier. -/
theorem macro_fusible_writes_rflags (i : X64Inst) (hFus : isMacroFusible i = true) :
    (descOf i).writeFlags = true ∧ (descOf i).isBarrier = false := by
  cases i with
  | cmpRR _ _ => simp [descOf]
  | cmpRI _ _ => simp [descOf]
  | testRR _ _ => simp [descOf]
  | addRR dst _ =>
    simp only [isMacroFusible, Bool.and_eq_true, bne_iff_ne] at hFus
    simp [descOf, writesFrameOrStack]; exact ⟨Ne.symm hFus.1, Ne.symm hFus.2⟩
  | addRI dst _ =>
    simp only [isMacroFusible, Bool.and_eq_true, bne_iff_ne] at hFus
    simp [descOf, writesFrameOrStack]; exact ⟨Ne.symm hFus.1, Ne.symm hFus.2⟩
  | subRR dst _ =>
    simp only [isMacroFusible, Bool.and_eq_true, bne_iff_ne] at hFus
    simp [descOf, writesFrameOrStack]; exact ⟨Ne.symm hFus.1, Ne.symm hFus.2⟩
  | subRI dst _ =>
    simp only [isMacroFusible, Bool.and_eq_true, bne_iff_ne] at hFus
    simp [descOf, writesFrameOrStack]; exact ⟨Ne.symm hFus.1, Ne.symm hFus.2⟩
  | andRR dst _ =>
    simp only [isMacroFusible, Bool.and_eq_true, bne_iff_ne] at hFus
    simp [descOf, writesFrameOrStack]; exact ⟨Ne.symm hFus.1, Ne.symm hFus.2⟩
  | andRI dst _ =>
    simp only [isMacroFusible, Bool.and_eq_true, bne_iff_ne] at hFus
    simp [descOf, writesFrameOrStack]; exact ⟨Ne.symm hFus.1, Ne.symm hFus.2⟩
  | _ => simp [isMacroFusible] at hFus

/--
info: 'ZedVerify.X64SchedTailcallSound.macro_fusible_writes_rflags' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.X64SchedTailcallSound.macro_fusible_writes_rflags

/-- **Theorem 10 (`macro_fusion_pinning_preserves_rflags`)**:
    Pinning any macro-fusible flag producer `f` (`cmp`/`test`/`add`/`sub`/`and`,
    `isMacroFusible f = true`) immediately adjacent to `jcc cc disp` while scheduling
    the preceding block prefix `pre` with any DAG-respecting permutation `π`:
    1. Keeps `(f, jcc cc disp)` strictly adjacent at slots `pre.length` and `pre.length + 1`
       with zero intervening instructions;
    2. Preserves the exact `RFLAGS` value produced by `f` live into `jcc`;
    3. Preserves the exact architectural state and branch taken/not-taken outcome! -/
theorem macro_fusion_pinning_preserves_rflags
    (pre : List X64Inst) (π : List Nat) (f : X64Inst) (cc : Nat) (disp : Int) (s : X64State)
    (hFus : isMacroFusible f = true)
    (hPerm : π.Perm (List.range pre.length))
    (hDag : RespectsDag pre π) :
    let orig := pre ++ [f, .jcc cc disp]
    let sched := scheduleWithFusionPin pre π f cc disp
    let sBeforeJccOrig := evalSeq s (pre ++ [f])
    let sBeforeJccSched := evalSeq s (applyPerm pre π ++ [f])
    (descOf f).writeFlags = true ∧
    sched[pre.length]'(by
      simp only [sched, scheduleWithFusionPin, applyPerm, List.length_append, List.length_map,
                 List.length_cons, List.length_nil]
      have hLen : π.length = pre.length := by simpa using hPerm.length_eq
      omega) = f ∧
    sched[pre.length + 1]'(by
      simp only [sched, scheduleWithFusionPin, applyPerm, List.length_append, List.length_map,
                 List.length_cons, List.length_nil]
      have hLen : π.length = pre.length := by simpa using hPerm.length_eq
      omega) = .jcc cc disp ∧
    sBeforeJccSched.rflags = sBeforeJccOrig.rflags ∧
    evalJccTaken cc sBeforeJccSched = evalJccTaken cc sBeforeJccOrig ∧
    evalSeq s sched = evalSeq s orig := by
  have hPreEq : evalSeq s (applyPerm pre π) = evalSeq s pre :=
    sched_dag_perm_equiv pre π s hPerm hDag
  have hLen : (applyPerm pre π).length = pre.length := by
    simp [applyPerm, hPerm.length_eq]
  have hStateBeforeJcc :
      evalSeq s (applyPerm pre π ++ [f]) = evalSeq s (pre ++ [f]) := by
    simp only [evalSeq, List.foldl_append]
    change (List.foldl (fun st inst => eval inst st) (evalSeq s (applyPerm pre π)) [f]) =
           (List.foldl (fun st inst => eval inst st) (evalSeq s pre) [f])
    rw [hPreEq]
  refine ⟨(macro_fusible_writes_rflags f hFus).1, ?_, ?_, ?_, ?_, ?_⟩
  · -- slot `pre.length` is `f`
    simp only [scheduleWithFusionPin]
    rw [List.getElem_append_right (by omega)]
    simp [hLen]
  · -- slot `pre.length + 1` is `jcc cc disp`
    simp only [scheduleWithFusionPin]
    rw [List.getElem_append_right (by omega)]
    have hSub : pre.length + 1 - (applyPerm pre π).length = 1 := by omega
    simp [hSub]
  · exact congrArg X64State.rflags hStateBeforeJcc
  · exact congrArg (evalJccTaken cc) hStateBeforeJcc
  · simp only [scheduleWithFusionPin, evalSeq, List.foldl_append]
    change (List.foldl (fun st inst => eval inst st) (evalSeq s (applyPerm pre π)) [f, .jcc cc disp]) =
           (List.foldl (fun st inst => eval inst st) (evalSeq s pre) [f, .jcc cc disp])
    rw [hPreEq]

/--
info: 'ZedVerify.X64SchedTailcallSound.macro_fusion_pinning_preserves_rflags' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.X64SchedTailcallSound.macro_fusion_pinning_preserves_rflags

/-- **Negative Control 2a (`neg_unpinned_flag_clobber_breaks_jcc`)**:
    Failing to pin `(cmp rax, 5, je tgt)` adjacent and hoisting an otherwise
    GPR-independent flag-modifying `add rcx, 1` between `cmp` and `je` clobbers
    `RFLAGS` (`0 → 1`) and flips the `je` branch decision (`true ≠ false`)! -/
theorem neg_unpinned_flag_clobber_breaks_jcc :
    let cmpInst := X64Inst.cmpRI REG_RAX 5
    let clobber := X64Inst.addRI REG_RCX 1
    let s0 := { zeroX64State with gpr := updReg zeroX64State.gpr REG_RAX 5 }
    let sPinned := evalSeq s0 [clobber, cmpInst]
    let sBroken := evalSeq s0 [cmpInst, clobber]
    isMacroFusible cmpInst = true ∧
    sPinned.rflags = 0 ∧
    sBroken.rflags = 1 ∧
    evalJccTaken 4 sPinned = true ∧
    evalJccTaken 4 sBroken = false ∧
    evalJccTaken 4 sPinned ≠ evalJccTaken 4 sBroken := by
  decide

/--
info: 'ZedVerify.X64SchedTailcallSound.neg_unpinned_flag_clobber_breaks_jcc' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.X64SchedTailcallSound.neg_unpinned_flag_clobber_breaks_jcc


/-! --- Part 2B: Sibling Tail-Call & Frame-Elision Soundness (`tailcall_opt.zed`) --- -/

/-- SysV AMD64 ABI register-argument maxima matching `ABI` in `x64_abi_consts.zed`. -/
def SYSV_GPR_ARG_MAX : Nat := 6
def SYSV_XMM_ARG_MAX : Nat := 8

/-- Ordered SysV AMD64 integer argument registers: `rdi, rsi, rdx, rcx, r8, r9`. -/
def sysvGprArgRegs : List (Fin 16) :=
  [REG_RDI, REG_RSI, REG_RDX, REG_RCX, REG_R8, REG_R9]

/-- Ordered SysV AMD64 floating-point argument registers: `xmm0..xmm7`. -/
def sysvXmmArgRegs : List (Fin 16) :=
  [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩,
   ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩, ⟨7, by decide⟩]

/-- SysV AMD64 callee-saved GPRs (`rbx, rbp, r12, r13, r14, r15`). -/
def sysvCalleeSavedGprs : List (Fin 16) :=
  [REG_RBX, REG_RBP, REG_R12, REG_R13, REG_R14, REG_R15]

/-- **Theorem 11 (`sysv_arg_callee_regs_disjoint`)**:
    SysV AMD64 GPR argument registers (`rdi, rsi, rdx, rcx, r8, r9`) are pairwise
    disjoint from all SysV callee-saved registers (`rbx, rbp, r12..r15`) and `rsp`! -/
theorem sysv_arg_callee_regs_disjoint :
    (∀ r ∈ sysvGprArgRegs, r ∉ sysvCalleeSavedGprs ∧ r ≠ REG_RSP) ∧
    sysvGprArgRegs.Nodup ∧
    sysvXmmArgRegs.Nodup ∧
    sysvCalleeSavedGprs.Nodup := by
  decide

/--
info: 'ZedVerify.X64SchedTailcallSound.sysv_arg_callee_regs_disjoint' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.X64SchedTailcallSound.sysv_arg_callee_regs_disjoint

/-- Scalar return type matching `is_scalar_ret_ty` (`TY[#i64]` / `TY[#f64]`) in
    `zed/backend/x64_full/tailcall_opt.zed`. -/
inductive ScalarRetTy where
  | i64
  | f64
  deriving DecidableEq, Repr

/-- Post-call instruction classification matching `classify_post_call_insts` in
    `zed/backend/x64_full/tailcall_opt.zed`. -/
inductive PostCallOp where
  | s1RcDrop  (objId : Nat)        -- inline Perceus `s1_rc_drop` (`BI_RELOC[#ir_rc_drop_inline]`)
  | stackStore (off : Int) (v : Int) -- post-call stack/heap store (`IR[#store_i64]`/`IR[#store_f64]`)
  | otherInst                        -- any other post-call instruction
  deriving DecidableEq, Repr

/-- Exact tail-call eligibility verdict matching `TailcallReason` in `tailcall_opt.zed`. -/
inductive TailcallReason where
  | eligibleDirect
  | eligibleIndirect
  | skippedCryptosafe
  | skippedPostCallRcDrop
  | skippedPostCallStore
  | skippedPostCallInst
  | skippedResultNotReturned
  | skippedTooManyGprArgs
  | skippedTooManyXmmArgs
  | skippedRetTypeMismatch
  deriving DecidableEq, Repr

/-- Call-site descriptor checked by `classifyTailcall` (matching `classify_call_site` in
    `zed/backend/x64_full/tailcall_opt.zed`). -/
structure CallSiteSpec where
  cryptosafe    : Bool
  isIndirect    : Bool
  returnsResult : Bool
  postOps       : List PostCallOp
  gprArgs       : List Int
  xmmArgs       : List Int
  callRetTy     : ScalarRetTy
  fnRetTy       : ScalarRetTy
  deriving DecidableEq, Repr

/-- Classifies blocking post-call ops matching `classify_post_call_insts` in `tailcall_opt.zed`. -/
def classifyPostOps (ops : List PostCallOp) : TailcallReason :=
  let hasRc := ops.any (fun op => match op with | .s1RcDrop _ => true | _ => false)
  let hasSt := ops.any (fun op => match op with | .stackStore _ _ => true | _ => false)
  if hasRc then .skippedPostCallRcDrop
  else if hasSt then .skippedPostCallStore
  else .skippedPostCallInst

/-- Exact tail-call eligibility classifier matching `classify_call_site` in `tailcall_opt.zed`. -/
def classifyTailcall (site : CallSiteSpec) : TailcallReason :=
  if site.cryptosafe then .skippedCryptosafe
  else if !site.returnsResult then .skippedResultNotReturned
  else if !site.postOps.isEmpty then classifyPostOps site.postOps
  else if site.callRetTy != site.fnRetTy then .skippedRetTypeMismatch
  else if site.gprArgs.length > SYSV_GPR_ARG_MAX then .skippedTooManyGprArgs
  else if site.xmmArgs.length > SYSV_XMM_ARG_MAX then .skippedTooManyXmmArgs
  else if site.isIndirect then .eligibleIndirect
  else .eligibleDirect

/-- Boolean eligibility predicate (`#eligibleDirect` or `#eligibleIndirect`). -/
def isTailcallEligible (site : CallSiteSpec) : Bool :=
  match classifyTailcall site with
  | .eligibleDirect   => true
  | .eligibleIndirect => true
  | _                 => false

/-- Architectural + Perceus RC heap machine state for SysV AMD64 call & tail-call verification. -/
structure TcState where
  rsp    : Int
  rbp    : Int
  gpr    : Fin 16 → Int
  xmm    : Fin 16 → Int
  stack  : Int → Int
  rcHeap : Nat → Nat

/-- Functional update on byte-addressed stack memory (8-byte word slot). -/
def writeStackWord (m : Int → Int) (addr val : Int) : Int → Int :=
  fun a => if a == addr then val else m a

/-- Functional Perceus RC decrement (`s1_rc_drop objId`: decrements live refcount by 1). -/
def rcDropHeap (h : Nat → Nat) (objId : Nat) : Nat → Nat :=
  fun id => if id == objId then h id - 1 else h id

/-- Total live Perceus reference count across a tracked set of heap objects. -/
def totalRc (h : Nat → Nat) (objs : List Nat) : Nat :=
  (objs.map h).sum

/-- Extracts the scalar SysV return value (`rax` for `i64`, `xmm0` for `f64`). -/
def TcState.retVal (st : TcState) : ScalarRetTy → Int
  | .i64 => st.gpr REG_RAX
  | .f64 => st.xmm ⟨0, by decide⟩

/-- `push rbp; mov rbp, rsp`. -/
def tcPushRbp (st : TcState) : TcState :=
  let rsp' := st.rsp - 8
  { st with rsp := rsp', rbp := rsp', stack := writeStackWord st.stack rsp' st.rbp }

/-- `pop rbp`. -/
def tcPopRbp (st : TcState) : TcState :=
  { st with rbp := st.stack st.rsp, rsp := st.rsp + 8 }

/-- `push r`. -/
def tcPushReg (st : TcState) (r : Fin 16) : TcState :=
  let rsp' := st.rsp - 8
  { st with rsp := rsp', stack := writeStackWord st.stack rsp' (st.gpr r) }

/-- `pop r`. -/
def tcPopReg (st : TcState) (r : Fin 16) : TcState :=
  { st with gpr := updReg st.gpr r (st.stack st.rsp), rsp := st.rsp + 8 }

/-- `push c_0 .. c_{k-1}`. -/
def tcPushRegs (st : TcState) (regs : List (Fin 16)) : TcState :=
  regs.foldl tcPushReg st

/-- `pop` a list of registers in order. -/
def tcPopRegs (st : TcState) (regs : List (Fin 16)) : TcState :=
  regs.foldl tcPopReg st

/-- `sub rsp, frame`. -/
def tcSubRsp (st : TcState) (frame : Nat) : TcState :=
  { st with rsp := st.rsp - (frame : Int) }

/-- `add rsp, frame`. -/
def tcAddRsp (st : TcState) (frame : Nat) : TcState :=
  { st with rsp := st.rsp + (frame : Int) }

/-- Framed SysV AMD64 prologue (`push rbp; mov rbp, rsp; push calleeRegs; sub rsp, frame`). -/
def tcPrologue (st : TcState) (calleeRegs : List (Fin 16)) (frame : Nat) : TcState :=
  tcSubRsp (tcPushRegs (tcPushRbp st) calleeRegs) frame

/-- Framed SysV AMD64 epilogue (`add rsp, frame; pop calleeRegs.reverse; pop rbp`). -/
def tcEpilogue (st : TcState) (calleeRegs : List (Fin 16)) (frame : Nat) : TcState :=
  tcPopRbp (tcPopRegs (tcAddRsp st frame) calleeRegs.reverse)

/-- Writes a list of argument values into an ordered register list (`rdi..r9` or `xmm0..xmm7`). -/
def loadArgRegs (rf : Fin 16 → Int) : List (Fin 16) → List Int → (Fin 16 → Int)
  | [], _ => rf
  | _, [] => rf
  | r :: rs, v :: vs => loadArgRegs (updReg rf r v) rs vs

/-- Writes overflow SysV stack arguments (`index ≥ 6` GPR) into outgoing slots `[rsp + 8*k]`. -/
def writeStackArgs (m : Int → Int) (baseRsp : Int) : Nat → List Int → (Int → Int)
  | _, [] => m
  | k, v :: vs => writeStackArgs (writeStackWord m (baseRsp + 8 * (k : Int)) v) baseRsp (k + 1) vs

/-- Marshals SysV AMD64 register + optional overflow stack arguments (`> 6` GPR or `> 8` XMM) into `st`. -/
def marshalSysVArgs (st : TcState) (gprArgs xmmArgs : List Int) : TcState :=
  let gpr' := loadArgRegs st.gpr sysvGprArgRegs gprArgs
  let xmm' := loadArgRegs st.xmm sysvXmmArgRegs xmmArgs
  let overflow := gprArgs.drop SYSV_GPR_ARG_MAX ++ xmmArgs.drop SYSV_XMM_ARG_MAX
  let stk' := writeStackArgs st.stack st.rsp 0 overflow
  { st with gpr := gpr', xmm := xmm', stack := stk' }

/-- Executes one post-call IR operation (Perceus `s1_rc_drop`, stack store, or other). -/
def execPostCallOp (st : TcState) : PostCallOp → TcState
  | .s1RcDrop objId     => { st with rcHeap := rcDropHeap st.rcHeap objId }
  | .stackStore off val => { st with stack := writeStackWord st.stack (st.rbp + off) val }
  | .otherInst          => st

/-- Executes a list of post-call operations in order. -/
def execPostCallOps (st : TcState) (ops : List PostCallOp) : TcState :=
  ops.foldl execPostCallOp st

/-- Pure SysV AMD64 register-argument callee model:
    - Computes deterministic `i64` return (`rax`), `f64` return (`xmm0`), and Perceus RC
      heap transition strictly from the 6 GPR arg regs, 8 XMM arg regs, and `rcHeap`
      (when entered at SysV entry alignment `rsp % 16 = 8`);
    - Preserves `rbp` and all callee-saved registers (`rbx, r12..r15`);
    - Executes its own `ret` popping the 8-byte return address (`rsp' = rsp + 8`). -/
structure SysVRegCallee where
  evalI64  : (Fin 16 → Int) → (Fin 16 → Int) → (Nat → Nat) → Int
  evalF64  : (Fin 16 → Int) → (Fin 16 → Int) → (Nat → Nat) → Int
  evalHeap : (Fin 16 → Int) → (Fin 16 → Int) → (Nat → Nat) → (Nat → Nat)
  -- Depends ONLY on SysV argument registers `sysvGprArgRegs` and `sysvXmmArgRegs`
  argsOnly : ∀ g1 g2 x1 x2 h,
    (∀ r ∈ sysvGprArgRegs, g1 r = g2 r) →
    (∀ x ∈ sysvXmmArgRegs, x1 x = x2 x) →
    evalI64 g1 x1 h = evalI64 g2 x2 h ∧
    evalF64 g1 x1 h = evalF64 g2 x2 h ∧
    evalHeap g1 x1 h = evalHeap g2 x2 h

/-- Executes a SysV register-argument callee entered with `st.rsp % 16 = 8` through
    to its `ret` (which pops the 8-byte return address: `rsp' = st.rsp + 8`). -/
def runSysVCallee (callee : SysVRegCallee) (st : TcState) : TcState :=
  { st with
    rsp    := st.rsp + 8
    gpr    := updReg st.gpr REG_RAX (callee.evalI64 st.gpr st.xmm st.rcHeap)
    xmm    := updReg st.xmm ⟨0, by decide⟩ (callee.evalF64 st.gpr st.xmm st.rcHeap)
    rcHeap := callee.evalHeap st.gpr st.xmm st.rcHeap }

/-- Standard framed `call callee; postOps; epilogue; ret` sequence starting from
    caller pre-call state `stPre` (after caller prologue & body). -/
def execStandardCallRet
    (callee : SysVRegCallee) (stPre : TcState)
    (calleeRegs : List (Fin 16)) (frame : Nat)
    (gprArgs xmmArgs : List Int) (postOps : List PostCallOp) (retPc : Int) : TcState :=
  let stMarsh := marshalSysVArgs stPre gprArgs xmmArgs
  -- `call callee` pushes 8-byte return PC onto stack (`rsp' = rsp - 8`, so `rsp' % 16 = 8`)
  let stCallEntry :=
    { stMarsh with
      rsp   := stMarsh.rsp - 8
      stack := writeStackWord stMarsh.stack (stMarsh.rsp - 8) retPc }
  let stAfterCall := runSysVCallee callee stCallEntry
  let stAfterPost := execPostCallOps stAfterCall postOps
  let stAfterEpi  := tcEpilogue stAfterPost calleeRegs frame
  -- Caller `ret` pops original caller return address (`rsp' = rsp + 8`)
  { stAfterEpi with rsp := stAfterEpi.rsp + 8 }

/-- Framed sibling tail-call `marshalSysVArgs; epilogue; jmp callee` starting from
    caller pre-call state `stPre` (no caller `call` push, no caller `ret`). -/
def execSiblingTailcall
    (callee : SysVRegCallee) (stPre : TcState)
    (calleeRegs : List (Fin 16)) (frame : Nat)
    (gprArgs xmmArgs : List Int) : TcState :=
  let stMarsh := marshalSysVArgs stPre gprArgs xmmArgs
  let stAfterEpi := tcEpilogue stMarsh calleeRegs frame
  -- `jmp callee`: enters callee directly at `st0.rsp` (`% 16 = 8`); callee's `ret` returns directly
  runSysVCallee callee stAfterEpi

/-- Frameless leaf sibling tail-call `marshalSysVArgs; jmp callee` (zero prologue/epilogue). -/
def execFramelessTailcall
    (callee : SysVRegCallee) (stPre : TcState)
    (gprArgs xmmArgs : List Int) : TcState :=
  let stMarsh := marshalSysVArgs stPre gprArgs xmmArgs
  runSysVCallee callee stMarsh

/-- Standard frameless `call` + `ret` (for frameless equivalence comparison). -/
def execFramelessCallRet
    (callee : SysVRegCallee) (stPre : TcState)
    (gprArgs xmmArgs : List Int) (postOps : List PostCallOp) (retPc : Int) : TcState :=
  let stMarsh := marshalSysVArgs stPre gprArgs xmmArgs
  let stCallEntry :=
    { stMarsh with
      rsp   := stMarsh.rsp - 8
      stack := writeStackWord stMarsh.stack (stMarsh.rsp - 8) retPc }
  let stAfterCall := runSysVCallee callee stCallEntry
  let stAfterPost := execPostCallOps stAfterCall postOps
  { stAfterPost with rsp := stAfterPost.rsp + 8 }

/-- Folding helpers for `tcPushRegs` and `tcPopRegs`. -/
private theorem tcPushRegs_cons (st : TcState) (r : Fin 16) (rs : List (Fin 16)) :
    tcPushRegs st (r :: rs) = tcPushRegs (tcPushReg st r) rs := rfl

private theorem tcPopRegs_cons (st : TcState) (r : Fin 16) (rs : List (Fin 16)) :
    tcPopRegs st (r :: rs) = tcPopRegs (tcPopReg st r) rs := rfl

/-- Helper: `tcPushRegs` decrements `rsp` by `8 * regs.length`. -/
private theorem tcPushRegs_rsp (regs : List (Fin 16)) :
    ∀ st : TcState, (tcPushRegs st regs).rsp = st.rsp - 8 * (regs.length : Int) := by
  induction regs with
  | nil => intro st; simp [tcPushRegs]
  | cons r rs ih =>
    intro st
    rw [tcPushRegs_cons, ih (tcPushReg st r)]
    simp only [tcPushReg, List.length_cons]; omega

/-- Helper: exact `rsp` after `tcPrologue`. -/
private theorem tcPrologue_rsp (st : TcState) (calleeRegs : List (Fin 16)) (frame : Nat) :
    (tcPrologue st calleeRegs frame).rsp =
      st.rsp - (((calleeRegs.length + 1) * 8 + frame : Nat) : Int) := by
  simp only [tcPrologue, tcSubRsp, tcPushRbp]
  rw [tcPushRegs_rsp]
  push_cast; omega

/-- Helper: `tcPushRegs` leaves stack slots `≥ st.rsp` untouched. -/
private theorem tcPushRegs_stack_above (regs : List (Fin 16)) :
    ∀ (st : TcState) (a : Int), st.rsp ≤ a →
      (tcPushRegs st regs).stack a = st.stack a := by
  induction regs with
  | nil => intro st a _; rfl
  | cons r rs ih =>
    intro st a hGe
    rw [tcPushRegs_cons, ih (tcPushReg st r) a (by simp [tcPushReg]; omega)]
    simp only [tcPushReg, writeStackWord]
    have hNe : (a == st.rsp - 8) = false := beq_false_of_ne (by omega)
    simp [hNe]

/-- Helper: `tcPopRegs` never modifies `stack`, `xmm`, or `rcHeap`. -/
private theorem tcPopRegs_preserves_other (regs : List (Fin 16)) :
    ∀ st : TcState,
      (tcPopRegs st regs).stack = st.stack ∧
      (tcPopRegs st regs).xmm = st.xmm ∧
      (tcPopRegs st regs).rcHeap = st.rcHeap := by
  induction regs with
  | nil => intro st; exact ⟨rfl, rfl, rfl⟩
  | cons r rs ih =>
    intro st
    rw [tcPopRegs_cons]
    have h := ih (tcPopReg st r)
    simpa [tcPopReg] using h

/-- Helper: `tcPopRegs` leaves any GPR `q ∉ regs` untouched. -/
private theorem tcPopRegs_gpr_outside (regs : List (Fin 16)) :
    ∀ (st : TcState) (q : Fin 16), q ∉ regs →
      (tcPopRegs st regs).gpr q = st.gpr q := by
  induction regs with
  | nil => intro st q _; rfl
  | cons r rs ih =>
    intro st q hNot
    have hNe : q ≠ r := fun h => hNot (h ▸ List.mem_cons_self ..)
    have hNotRs : q ∉ rs := fun h => hNot (List.mem_cons_of_mem r h)
    rw [tcPopRegs_cons, ih (tcPopReg st r) q hNotRs]
    simp only [tcPopReg]
    exact updReg_ne _ _ _ _ hNe

/-- Helper: `tcPopRegs` over `(r :: rs).reverse`. -/
private theorem tcPopRegs_reverse_cons (st : TcState) (r : Fin 16) (rs : List (Fin 16)) :
    tcPopRegs st (r :: rs).reverse = tcPopReg (tcPopRegs st rs.reverse) r := by
  simp [tcPopRegs, List.reverse_cons]

/-- Helper: `tcPushRegs` followed by body + `tcPopRegs reverse` restores `rsp` and all `regs`. -/
private theorem tc_push_pop_restores (regs : List (Fin 16)) :
    ∀ (st0 stAfter : TcState),
      regs.Nodup →
      stAfter.rsp = (tcPushRegs st0 regs).rsp →
      (∀ a : Int, (tcPushRegs st0 regs).rsp ≤ a → a < st0.rsp →
        stAfter.stack a = (tcPushRegs st0 regs).stack a) →
      (tcPopRegs stAfter regs.reverse).rsp = st0.rsp ∧
      (∀ r ∈ regs, (tcPopRegs stAfter regs.reverse).gpr r = st0.gpr r) := by
  induction regs with
  | nil =>
    intro st0 stAfter _ hRsp _
    simp only [List.reverse_nil, tcPopRegs, List.foldl_nil, tcPushRegs] at hRsp ⊢
    exact ⟨hRsp, fun _ h => nomatch h⟩
  | cons r rs ih =>
    intro st0 stAfter hNodup hRsp hStackEq
    rw [List.nodup_cons] at hNodup
    rcases hNodup with ⟨hNotInRs, hNodupRs⟩
    let st1 := tcPushReg st0 r
    have hRsp1 : stAfter.rsp = (tcPushRegs st1 rs).rsp := by
      simpa [tcPushRegs, List.foldl_cons, st1] using hRsp
    have hStack1 : ∀ a : Int, (tcPushRegs st1 rs).rsp ≤ a → a < st1.rsp →
        stAfter.stack a = (tcPushRegs st1 rs).stack a := by
      intro a hLo hHi
      have hHi0 : a < st0.rsp := by simp [st1, tcPushReg] at hHi; omega
      simpa [tcPushRegs, List.foldl_cons, st1] using
        hStackEq a (by simpa [tcPushRegs, List.foldl_cons, st1] using hLo) hHi0
    have hIh := ih st1 stAfter hNodupRs hRsp1 hStack1
    rw [tcPopRegs_reverse_cons]
    have hPopRsp : (tcPopRegs stAfter rs.reverse).rsp = st1.rsp := hIh.1
    have hPopStack : (tcPopRegs stAfter rs.reverse).stack st1.rsp = st0.gpr r := by
      rw [(tcPopRegs_preserves_other rs.reverse stAfter).1]
      have hLo : (tcPushRegs st0 (r :: rs)).rsp ≤ st1.rsp := by
        rw [tcPushRegs_rsp]; simp [st1, tcPushReg]; omega
      have hHi : st1.rsp < st0.rsp := by simp [st1, tcPushReg]; omega
      rw [hStackEq st1.rsp hLo hHi]
      change (tcPushRegs st1 rs).stack st1.rsp = st0.gpr r
      rw [tcPushRegs_stack_above rs st1 st1.rsp (Int.le_refl _)]
      simp [st1, tcPushReg, writeStackWord]
    constructor
    · simp only [tcPopReg]; rw [hPopRsp]; simp only [st1, tcPushReg]; omega
    · intro q hq
      cases List.mem_cons.mp hq with
      | inl hEq =>
        subst hEq
        simp only [tcPopReg, updReg_eq]
        rw [hPopRsp]
        exact hPopStack
      | inr hInRs =>
        have hNe : q ≠ r := fun h => hNotInRs (h ▸ hInRs)
        simp only [tcPopReg]
        rw [updReg_ne _ r q _ hNe]
        simpa [st1, tcPushReg] using hIh.2 q hInRs

/-- Helper: `loadArgRegs` leaves any register outside `regs` untouched. -/
private theorem loadArgRegs_outside (rf : Fin 16 → Int) (regs : List (Fin 16))
    (vals : List Int) (q : Fin 16) (hNot : q ∉ regs) :
    loadArgRegs rf regs vals q = rf q := by
  induction regs generalizing rf vals with
  | nil => rfl
  | cons r rs ih =>
    cases vals with
    | nil => rfl
    | cons v vs =>
      have hNe : q ≠ r := fun h => hNot (h ▸ List.mem_cons_self ..)
      have hNotRs : q ∉ rs := fun h => hNot (List.mem_cons_of_mem r h)
      simp only [loadArgRegs]
      rw [ih (updReg rf r v) vs hNotRs]
      exact updReg_ne _ _ _ _ hNe

/-- Helper: when `gprArgs.length ≤ 6` and `xmmArgs.length ≤ 8`, `marshalSysVArgs`
    writes zero stack-argument slots and leaves `stack`, `rsp`, `rbp`, and `rcHeap`
    completely unchanged. -/
private theorem marshalSysVArgs_regOnly_preserves (st : TcState)
    (gprArgs xmmArgs : List Int)
    (hGpr : gprArgs.length ≤ SYSV_GPR_ARG_MAX)
    (hXmm : xmmArgs.length ≤ SYSV_XMM_ARG_MAX) :
    (marshalSysVArgs st gprArgs xmmArgs).rsp = st.rsp ∧
    (marshalSysVArgs st gprArgs xmmArgs).rbp = st.rbp ∧
    (marshalSysVArgs st gprArgs xmmArgs).stack = st.stack ∧
    (marshalSysVArgs st gprArgs xmmArgs).rcHeap = st.rcHeap := by
  have hDropG : gprArgs.drop SYSV_GPR_ARG_MAX = [] := List.drop_eq_nil_of_le hGpr
  have hDropX : xmmArgs.drop SYSV_XMM_ARG_MAX = [] := List.drop_eq_nil_of_le hXmm
  simp [marshalSysVArgs, hDropG, hDropX, writeStackArgs]

/-- Helper: extracting eligibility preconditions (`postOps = []`, `≤ 6` GPR, `≤ 8` XMM)
    from `isTailcallEligible site = true`. -/
private theorem eligible_implies_preconds (site : CallSiteSpec)
    (hElig : isTailcallEligible site = true) :
    site.postOps = [] ∧
    site.gprArgs.length ≤ SYSV_GPR_ARG_MAX ∧
    site.xmmArgs.length ≤ SYSV_XMM_ARG_MAX := by
  have hNotCs : site.cryptosafe = false := by
    cases h : site.cryptosafe <;> simp [isTailcallEligible, classifyTailcall, h] at hElig ⊢
  have hRetRes : site.returnsResult = true := by
    cases h : site.returnsResult <;>
      simp [isTailcallEligible, classifyTailcall, hNotCs, h] at hElig ⊢
  have hEmpty : site.postOps.isEmpty = true := by
    cases h : site.postOps.isEmpty with
    | true => rfl
    | false =>
      simp only [isTailcallEligible, classifyTailcall, hNotCs, hRetRes, h,
                 Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hElig
      unfold classifyPostOps at hElig
      cases h1 : site.postOps.any (fun op => match op with | .s1RcDrop _ => true | _ => false) <;>
        cases h2 : site.postOps.any (fun op => match op with | .stackStore _ _ => true | _ => false) <;>
        simp [h1, h2] at hElig
  have hPostNil : site.postOps = [] := List.isEmpty_iff.mp hEmpty
  have hTyEq : (site.callRetTy != site.fnRetTy) = false := by
    cases h : (site.callRetTy != site.fnRetTy) <;>
      simp [isTailcallEligible, classifyTailcall, hNotCs, hRetRes, hEmpty, h] at hElig ⊢
  have hGprLe : site.gprArgs.length ≤ SYSV_GPR_ARG_MAX := by
    by_cases hGt : site.gprArgs.length > SYSV_GPR_ARG_MAX
    · simp [isTailcallEligible, classifyTailcall, hNotCs, hRetRes, hEmpty, hTyEq, hGt] at hElig
    · omega
  have hXmmLe : site.xmmArgs.length ≤ SYSV_XMM_ARG_MAX := by
    by_cases hGt : site.xmmArgs.length > SYSV_XMM_ARG_MAX
    · have hNotGprGt : ¬ (site.gprArgs.length > SYSV_GPR_ARG_MAX) := by omega
      simp [isTailcallEligible, classifyTailcall, hNotCs, hRetRes, hEmpty, hTyEq,
            hNotGprGt, hGt] at hElig
    · omega
  exact ⟨hPostNil, hGprLe, hXmmLe⟩

/-- **Theorem 12 (`epilogue_preserves_sysv_args_and_align`)**:
    When `calleeRegs` is a nodup subset of SysV callee-saved GPRs (`rbx, r12..r15`)
    and `stPre` has balanced `rsp` and intact saved-register area after `tcPrologue`:
    marshaling `≤ 6` GPR + `≤ 8` XMM args and running `tcEpilogue`:
    1. Restores `rsp = st0.rsp` (so `st0.rsp % 16 = 8` holds at `jmp callee`!);
    2. Restores `rbp = st0.rbp` and every `r ∈ calleeRegs` to `st0.gpr r`;
    3. Preserves EVERY marshaled SysV GPR arg (`rdi..r9`), EVERY XMM arg (`xmm0..xmm7`),
       and the exact Perceus `rcHeap`! -/
theorem epilogue_preserves_sysv_args_and_align
    (st0 stPre : TcState) (calleeRegs : List (Fin 16)) (frame : Nat)
    (gprArgs xmmArgs : List Int)
    (hNodup : calleeRegs.Nodup)
    (hCalleeSub : ∀ r ∈ calleeRegs, r ∈ sysvCalleeSavedGprs)
    (hGprLe : gprArgs.length ≤ SYSV_GPR_ARG_MAX)
    (hXmmLe : xmmArgs.length ≤ SYSV_XMM_ARG_MAX)
    (hEntryAlign : st0.rsp % 16 = 8)
    (hPreRsp : stPre.rsp = (tcPrologue st0 calleeRegs frame).rsp)
    (hSavedIntact : ∀ a : Int,
      (tcPrologue st0 calleeRegs frame).rsp + (frame : Int) ≤ a →
      a < st0.rsp →
      stPre.stack a = (tcPrologue st0 calleeRegs frame).stack a) :
    let stMarsh := marshalSysVArgs stPre gprArgs xmmArgs
    let stEpi := tcEpilogue stMarsh calleeRegs frame
    stEpi.rsp = st0.rsp ∧
    stEpi.rsp % 16 = 8 ∧
    stEpi.rbp = st0.rbp ∧
    (∀ r ∈ calleeRegs, stEpi.gpr r = st0.gpr r) ∧
    (∀ r ∈ sysvGprArgRegs, stEpi.gpr r = stMarsh.gpr r) ∧
    (∀ x ∈ sysvXmmArgRegs, stEpi.xmm x = stMarsh.xmm x) ∧
    stEpi.rcHeap = stPre.rcHeap := by
  rcases marshalSysVArgs_regOnly_preserves stPre gprArgs xmmArgs hGprLe hXmmLe with
    ⟨hMrsp, hMrbp, hMstk, hMheap⟩
  let stMarsh := marshalSysVArgs stPre gprArgs xmmArgs
  let stRbp := tcPushRbp st0
  let stAfterAdd := tcAddRsp stMarsh frame
  have hAddRsp : stAfterAdd.rsp = (tcPushRegs stRbp calleeRegs).rsp := by
    change stMarsh.rsp + (frame : Int) = (tcPushRegs stRbp calleeRegs).rsp
    have hMarshRsp : stMarsh.rsp = stPre.rsp := hMrsp
    rw [hMarshRsp, hPreRsp]
    simp only [tcPrologue, tcSubRsp, stRbp]
    omega
  have hAddStack : ∀ a : Int, (tcPushRegs stRbp calleeRegs).rsp ≤ a → a < stRbp.rsp →
      stAfterAdd.stack a = (tcPushRegs stRbp calleeRegs).stack a := by
    intro a hLo hHi
    have hLo' : (tcPrologue st0 calleeRegs frame).rsp + (frame : Int) ≤ a := by
      simp only [tcPrologue, tcSubRsp, stRbp] at hLo ⊢; omega
    have hHi' : a < st0.rsp := by
      simp only [stRbp, tcPushRbp] at hHi; omega
    change stMarsh.stack a = (tcPushRegs stRbp calleeRegs).stack a
    have hMarshStk : stMarsh.stack = stPre.stack := hMstk
    rw [hMarshStk]
    simpa [tcPrologue, tcSubRsp, stRbp] using hSavedIntact a hLo' hHi'
  have hPop := tc_push_pop_restores calleeRegs stRbp stAfterAdd hNodup hAddRsp hAddStack
  have hOther := tcPopRegs_preserves_other calleeRegs.reverse stAfterAdd
  have hRbpSlot : (tcPopRegs stAfterAdd calleeRegs.reverse).stack stRbp.rsp = st0.rbp := by
    rw [hOther.1]
    have hLo : (tcPrologue st0 calleeRegs frame).rsp + (frame : Int) ≤ stRbp.rsp := by
      rw [tcPrologue_rsp]; simp only [stRbp, tcPushRbp]; push_cast; omega
    have hHi : stRbp.rsp < st0.rsp := by simp [stRbp, tcPushRbp]; omega
    have hEq := hSavedIntact stRbp.rsp hLo hHi
    change stMarsh.stack stRbp.rsp = st0.rbp
    have hMarshStk : stMarsh.stack = stPre.stack := hMstk
    rw [hMarshStk, hEq]
    simp only [tcPrologue, tcSubRsp]
    rw [tcPushRegs_stack_above calleeRegs stRbp stRbp.rsp (Int.le_refl _)]
    simp [stRbp, tcPushRbp, writeStackWord]
  have hRspEq : (tcEpilogue stMarsh calleeRegs frame).rsp = st0.rsp := by
    simp only [tcEpilogue, tcPopRbp]
    change (tcPopRegs stAfterAdd calleeRegs.reverse).rsp + 8 = st0.rsp
    rw [hPop.1]; simp only [stRbp, tcPushRbp]; omega
  refine ⟨hRspEq, by rw [hRspEq]; exact hEntryAlign, ?_, ?_, ?_, ?_, ?_⟩
  · -- rbp restored
    simp only [tcEpilogue, tcPopRbp]
    change (tcPopRegs stAfterAdd calleeRegs.reverse).stack
      (tcPopRegs stAfterAdd calleeRegs.reverse).rsp = st0.rbp
    rw [hPop.1]; exact hRbpSlot
  · -- calleeRegs restored
    intro r hr
    simp only [tcEpilogue, tcPopRbp]
    change (tcPopRegs stAfterAdd calleeRegs.reverse).gpr r = st0.gpr r
    simpa [stRbp, tcPushRbp] using hPop.2 r hr
  · -- SysV GPR arg regs untouched by epilogue
    intro r hr
    have hNotCallee : r ∉ calleeRegs.reverse := by
      intro hMem
      have hInC : r ∈ calleeRegs := List.mem_reverse.mp hMem
      exact (sysv_arg_callee_regs_disjoint.1 r hr).1 (hCalleeSub r hInC)
    simp only [tcEpilogue, tcPopRbp]
    change (tcPopRegs stAfterAdd calleeRegs.reverse).gpr r = stMarsh.gpr r
    rw [tcPopRegs_gpr_outside calleeRegs.reverse stAfterAdd r hNotCallee]
    rfl
  · -- SysV XMM arg regs untouched by epilogue
    intro x _
    simp only [tcEpilogue, tcPopRbp]
    change (tcPopRegs stAfterAdd calleeRegs.reverse).xmm x = stMarsh.xmm x
    rw [hOther.2.1]; rfl
  · -- Perceus rcHeap untouched by epilogue
    simp only [tcEpilogue, tcPopRbp]
    change (tcPopRegs stAfterAdd calleeRegs.reverse).rcHeap = stPre.rcHeap
    rw [hOther.2.2]; exact hMheap

/--
info: 'ZedVerify.X64SchedTailcallSound.epilogue_preserves_sysv_args_and_align' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.X64SchedTailcallSound.epilogue_preserves_sysv_args_and_align

/-- **Theorem 13 (`sibling_tailcall_sound`)**:
    For ANY eligible SysV AMD64 register-only sibling tail-call (`!cryptosafe`,
    `≤ 6` GPR args, `≤ 8` XMM args, zero post-call RC drops/stores, uniform scalar
    return type `i64`/`f64`), in a 16-byte-aligned framed function (`st0.rsp % 16 = 8`,
    `(calleeRegs.length * 8 + frame) % 16 = 0`), replacing `call callee; epilogue; ret`
    with `epilogue; jmp callee` preserves ALL FOUR invariants:
    1. Exact return value (`rax` for `i64`, `xmm0` for `f64`);
    2. Exact Perceus RC heap & total live refcount balance across all objects;
    3. Exact caller `rbp` and all callee-saved registers (`rbx, r12..r15`);
    4. Exact 16-byte `RSP` alignment (`st0.rsp % 16 = 8` at `jmp callee`, and
       `final.rsp = st0.rsp + 8` with `final.rsp % 16 = 0` upon return)! -/
theorem sibling_tailcall_sound
    (callee : SysVRegCallee) (site : CallSiteSpec)
    (st0 stPre : TcState) (calleeRegs : List (Fin 16)) (frame : Nat) (retPc : Int)
    (trackedObjs : List Nat)
    (hElig : isTailcallEligible site = true)
    (hNodup : calleeRegs.Nodup)
    (hCalleeSub : ∀ r ∈ calleeRegs, r ∈ sysvCalleeSavedGprs)
    (hEntryAlign : st0.rsp % 16 = 8)
    (hFrameAlign : (calleeRegs.length * 8 + frame) % 16 = 0)
    (hPreRsp : stPre.rsp = (tcPrologue st0 calleeRegs frame).rsp)
    (hSavedIntact : ∀ a : Int,
      (tcPrologue st0 calleeRegs frame).rsp + (frame : Int) ≤ a →
      a < st0.rsp →
      stPre.stack a = (tcPrologue st0 calleeRegs frame).stack a) :
    let stStd := execStandardCallRet callee stPre calleeRegs frame
                   site.gprArgs site.xmmArgs site.postOps retPc
    let stTail := execSiblingTailcall callee stPre calleeRegs frame
                    site.gprArgs site.xmmArgs
    -- (0) Pre-call stack alignment at `call` site vs `jmp` site
    stPre.rsp % 16 = 0 ∧
    (tcEpilogue (marshalSysVArgs stPre site.gprArgs site.xmmArgs) calleeRegs frame).rsp % 16 = 8 ∧
    -- (1) Exact scalar return value preserved (`rax` or `xmm0`)
    stTail.retVal site.fnRetTy = stStd.retVal site.fnRetTy ∧
    -- (2) Exact Perceus RC heap & total live refcount balance preserved
    stTail.rcHeap = stStd.rcHeap ∧
    totalRc stTail.rcHeap trackedObjs = totalRc stStd.rcHeap trackedObjs ∧
    -- (3) Callee-saved registers & `rbp` preserved identically to `st0` and `stStd`
    stTail.rbp = st0.rbp ∧ stTail.rbp = stStd.rbp ∧
    (∀ r ∈ calleeRegs, stTail.gpr r = st0.gpr r ∧ stTail.gpr r = stStd.gpr r) ∧
    -- (4) Exact 16-byte `RSP` alignment on return
    stTail.rsp = st0.rsp + 8 ∧ stTail.rsp = stStd.rsp ∧ stTail.rsp % 16 = 0 := by
  rcases eligible_implies_preconds site hElig with ⟨hPostNil, hGprLe, hXmmLe⟩
  have hProAlign : stPre.rsp % 16 = 0 := by
    rw [hPreRsp, tcPrologue_rsp]; omega
  -- Epilogue properties for the sibling tail-call path
  have hEpiTail := epilogue_preserves_sysv_args_and_align st0 stPre calleeRegs frame
    site.gprArgs site.xmmArgs hNodup hCalleeSub hGprLe hXmmLe hEntryAlign hPreRsp hSavedIntact
  -- Compare callee inputs between tail-call and standard-call paths
  let stMarsh := marshalSysVArgs stPre site.gprArgs site.xmmArgs
  let stEpiTail := tcEpilogue stMarsh calleeRegs frame
  let stCallEntry :=
    { stMarsh with
      rsp := stMarsh.rsp - 8
      stack := writeStackWord stMarsh.stack (stMarsh.rsp - 8) retPc }
  rcases marshalSysVArgs_regOnly_preserves stPre site.gprArgs site.xmmArgs hGprLe hXmmLe with
    ⟨hMrsp, _, hMstk, hMheap⟩
  have hMarshRsp : stMarsh.rsp = stPre.rsp := hMrsp
  have hMarshStk : stMarsh.stack = stPre.stack := hMstk
  have hMarshHeap : stMarsh.rcHeap = stPre.rcHeap := hMheap
  have hCalleeEq := callee.argsOnly stEpiTail.gpr stCallEntry.gpr stEpiTail.xmm stCallEntry.xmm
    stPre.rcHeap hEpiTail.2.2.2.2.1 hEpiTail.2.2.2.2.2.1
  -- Standard call path: after `runSysVCallee`, stack `[stPro.rsp + frame, st0.rsp)` is STILL intact
  -- because `call` only wrote `stMarsh.rsp - 8 < stPro.rsp ≤ stPro.rsp + frame`!
  let stAfterCall := runSysVCallee callee stCallEntry
  have hAfterCallRsp : stAfterCall.rsp = (tcPrologue st0 calleeRegs frame).rsp := by
    change (stMarsh.rsp - 8) + 8 = (tcPrologue st0 calleeRegs frame).rsp
    rw [hMarshRsp, hPreRsp]; omega
  have hAfterCallStack : ∀ a : Int,
      (tcPrologue st0 calleeRegs frame).rsp + (frame : Int) ≤ a →
      a < st0.rsp →
      stAfterCall.stack a = (tcPrologue st0 calleeRegs frame).stack a := by
    intro a hLo hHi
    simp only [stAfterCall, runSysVCallee, stCallEntry, writeStackWord]
    have hNe : (a == stMarsh.rsp - 8) = false :=
      beq_false_of_ne (by rw [hMarshRsp, hPreRsp]; omega)
    simp only [hNe, Bool.false_eq_true, ↓reduceIte]
    rw [hMarshStk]
    exact hSavedIntact a hLo hHi
  -- Standard epilogue restoration
  let stRbp := tcPushRbp st0
  let stStdAfterAdd := tcAddRsp stAfterCall frame
  have hStdAddRsp : stStdAfterAdd.rsp = (tcPushRegs stRbp calleeRegs).rsp := by
    simp only [stStdAfterAdd, tcAddRsp, hAfterCallRsp, tcPrologue, tcSubRsp, stRbp]; omega
  have hStdAddStack : ∀ a : Int, (tcPushRegs stRbp calleeRegs).rsp ≤ a → a < stRbp.rsp →
      stStdAfterAdd.stack a = (tcPushRegs stRbp calleeRegs).stack a := by
    intro a hLo hHi
    have hLo' : (tcPrologue st0 calleeRegs frame).rsp + (frame : Int) ≤ a := by
      simp only [tcPrologue, tcSubRsp, stRbp] at hLo ⊢; omega
    have hHi' : a < st0.rsp := by simp only [stRbp, tcPushRbp] at hHi; omega
    simpa [stStdAfterAdd, tcAddRsp, tcPrologue, tcSubRsp, stRbp] using
      hAfterCallStack a hLo' hHi'
  have hStdPop := tc_push_pop_restores calleeRegs stRbp stStdAfterAdd hNodup hStdAddRsp hStdAddStack
  have hStdOther := tcPopRegs_preserves_other calleeRegs.reverse stStdAfterAdd
  have hStdRbpSlot : (tcPopRegs stStdAfterAdd calleeRegs.reverse).stack stRbp.rsp = st0.rbp := by
    rw [hStdOther.1]
    have hLo : (tcPrologue st0 calleeRegs frame).rsp + (frame : Int) ≤ stRbp.rsp := by
      rw [tcPrologue_rsp]; simp only [stRbp, tcPushRbp]; push_cast; omega
    have hHi : stRbp.rsp < st0.rsp := by simp [stRbp, tcPushRbp]; omega
    have hEq := hAfterCallStack stRbp.rsp hLo hHi
    simp only [stStdAfterAdd, tcAddRsp]
    rw [hEq]
    simp only [tcPrologue, tcSubRsp]
    rw [tcPushRegs_stack_above calleeRegs stRbp stRbp.rsp (Int.le_refl _)]
    simp [stRbp, tcPushRbp, writeStackWord]
  -- Standard epilogue does not clobber `rax` (not callee-saved!) or `xmm0`
  have hRaxNotCallee : REG_RAX ∉ calleeRegs.reverse := by
    intro hMem
    have hIn := hCalleeSub REG_RAX (List.mem_reverse.mp hMem)
    simp [sysvCalleeSavedGprs, REG_RAX, REG_RBX, REG_RBP, REG_R12, REG_R13, REG_R14, REG_R15] at hIn
  -- Assemble all conclusions
  have hStdHeap : (execStandardCallRet callee stPre calleeRegs frame
      site.gprArgs site.xmmArgs site.postOps retPc).rcHeap =
      callee.evalHeap stCallEntry.gpr stCallEntry.xmm stPre.rcHeap := by
    simp only [execStandardCallRet, hPostNil, execPostCallOps, List.foldl_nil,
               tcEpilogue, tcPopRbp]
    change (tcPopRegs stStdAfterAdd calleeRegs.reverse).rcHeap = _
    rw [hStdOther.2.2]
    change callee.evalHeap stCallEntry.gpr stCallEntry.xmm stMarsh.rcHeap = _
    rw [hMarshHeap]
  have hTailHeap : (execSiblingTailcall callee stPre calleeRegs frame
      site.gprArgs site.xmmArgs).rcHeap =
      callee.evalHeap stEpiTail.gpr stEpiTail.xmm stPre.rcHeap := by
    simp only [execSiblingTailcall, runSysVCallee]
    change callee.evalHeap stEpiTail.gpr stEpiTail.xmm stEpiTail.rcHeap = _
    rw [hEpiTail.2.2.2.2.2.2]
  have hHeapEq :
      (execSiblingTailcall callee stPre calleeRegs frame site.gprArgs site.xmmArgs).rcHeap =
      (execStandardCallRet callee stPre calleeRegs frame
        site.gprArgs site.xmmArgs site.postOps retPc).rcHeap := by
    rw [hTailHeap, hStdHeap]
    exact hCalleeEq.2.2
  have hTailRsp : (execSiblingTailcall callee stPre calleeRegs frame
      site.gprArgs site.xmmArgs).rsp = st0.rsp + 8 := by
    simp only [execSiblingTailcall, runSysVCallee]
    change stEpiTail.rsp + 8 = st0.rsp + 8
    rw [hEpiTail.1]
  have hStdRsp : (execStandardCallRet callee stPre calleeRegs frame
      site.gprArgs site.xmmArgs site.postOps retPc).rsp = st0.rsp + 8 := by
    simp only [execStandardCallRet, hPostNil, execPostCallOps, List.foldl_nil,
               tcEpilogue, tcPopRbp]
    change (tcPopRegs stStdAfterAdd calleeRegs.reverse).rsp + 8 + 8 = st0.rsp + 8
    rw [hStdPop.1]; simp only [stRbp, tcPushRbp]; omega
  refine ⟨hProAlign, hEpiTail.2.1, ?_, hHeapEq, by rw [hHeapEq], ?_, ?_, ?_,
          hTailRsp, by rw [hTailRsp, hStdRsp], by rw [hTailRsp]; omega⟩
  · -- (1) Return value preserved for both `i64` (`rax`) and `f64` (`xmm0`)
    cases site.fnRetTy with
    | i64 =>
      simp only [TcState.retVal, execSiblingTailcall, execStandardCallRet, hPostNil,
                 execPostCallOps, List.foldl_nil, tcEpilogue, tcPopRbp]
      change (runSysVCallee callee stEpiTail).gpr REG_RAX =
             (tcPopRegs stStdAfterAdd calleeRegs.reverse).gpr REG_RAX
      rw [tcPopRegs_gpr_outside calleeRegs.reverse stStdAfterAdd REG_RAX hRaxNotCallee]
      simp only [runSysVCallee, updReg_eq, stStdAfterAdd, tcAddRsp, stAfterCall]
      change callee.evalI64 stEpiTail.gpr stEpiTail.xmm stEpiTail.rcHeap =
             callee.evalI64 stCallEntry.gpr stCallEntry.xmm stMarsh.rcHeap
      rw [hEpiTail.2.2.2.2.2.2, hMarshHeap]
      exact hCalleeEq.1
    | f64 =>
      simp only [TcState.retVal, execSiblingTailcall, execStandardCallRet, hPostNil,
                 execPostCallOps, List.foldl_nil, tcEpilogue, tcPopRbp]
      change (runSysVCallee callee stEpiTail).xmm ⟨0, by decide⟩ =
             (tcPopRegs stStdAfterAdd calleeRegs.reverse).xmm ⟨0, by decide⟩
      rw [hStdOther.2.1]
      simp only [runSysVCallee, updReg_eq, stStdAfterAdd, tcAddRsp, stAfterCall]
      change callee.evalF64 stEpiTail.gpr stEpiTail.xmm stEpiTail.rcHeap =
             callee.evalF64 stCallEntry.gpr stCallEntry.xmm stMarsh.rcHeap
      rw [hEpiTail.2.2.2.2.2.2, hMarshHeap]
      exact hCalleeEq.2.1
  · -- (3a) `stTail.rbp = st0.rbp`
    simp only [execSiblingTailcall, runSysVCallee]
    exact hEpiTail.2.2.1
  · -- (3b) `stTail.rbp = stStd.rbp`
    have hStdRbp : (execStandardCallRet callee stPre calleeRegs frame
        site.gprArgs site.xmmArgs site.postOps retPc).rbp = st0.rbp := by
      simp only [execStandardCallRet, hPostNil, execPostCallOps, List.foldl_nil,
                 tcEpilogue, tcPopRbp]
      change (tcPopRegs stStdAfterAdd calleeRegs.reverse).stack
        (tcPopRegs stStdAfterAdd calleeRegs.reverse).rsp = st0.rbp
      rw [hStdPop.1]; exact hStdRbpSlot
    simp only [execSiblingTailcall, runSysVCallee]
    rw [hEpiTail.2.2.1, hStdRbp]
  · -- (3c) Callee-saved registers preserved identically
    intro r hr
    have hNeRax : r ≠ REG_RAX := by
      intro hEq
      have hIn := hCalleeSub r hr
      rw [hEq] at hIn
      simp [sysvCalleeSavedGprs, REG_RAX, REG_RBX, REG_RBP, REG_R12, REG_R13, REG_R14, REG_R15] at hIn
    have hTailR : (execSiblingTailcall callee stPre calleeRegs frame
        site.gprArgs site.xmmArgs).gpr r = st0.gpr r := by
      simp only [execSiblingTailcall, runSysVCallee]
      rw [updReg_ne _ _ _ _ hNeRax]
      exact hEpiTail.2.2.2.1 r hr
    have hStdR : (execStandardCallRet callee stPre calleeRegs frame
        site.gprArgs site.xmmArgs site.postOps retPc).gpr r = st0.gpr r := by
      simp only [execStandardCallRet, hPostNil, execPostCallOps, List.foldl_nil,
                 tcEpilogue, tcPopRbp]
      change (tcPopRegs stStdAfterAdd calleeRegs.reverse).gpr r = st0.gpr r
      simpa [stRbp, tcPushRbp] using hStdPop.2 r hr
    exact ⟨hTailR, by rw [hTailR, hStdR]⟩

/--
info: 'ZedVerify.X64SchedTailcallSound.sibling_tailcall_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.X64SchedTailcallSound.sibling_tailcall_sound

/-- **Theorem 14 (`frameless_leaf_tailcall_sound`)**:
    When `check_frame_elision_ready` / `is_frameless_leaf` elides the caller's frame
    (`calleeRegs = []`, `frame = 0`, body preserves `rsp = st0.rsp`, `rbp = st0.rbp`,
    and all `sysvCalleeSavedGprs`), a direct frameless sibling tail-call `marshal; jmp callee`
    preserves:
    1. Exact scalar return value (`rax` or `xmm0`);
    2. Exact Perceus RC heap & live refcount balance;
    3. Exact `rbp` and all SysV callee-saved registers (`rbx, r12..r15`);
    4. Exact 16-byte `RSP` alignment (`st0.rsp % 16 = 8` at `jmp callee`,
       `final.rsp = st0.rsp + 8` with `final.rsp % 16 = 0` upon return)! -/
theorem frameless_leaf_tailcall_sound
    (callee : SysVRegCallee) (site : CallSiteSpec)
    (st0 stPre : TcState) (retPc : Int) (trackedObjs : List Nat)
    (hElig : isTailcallEligible site = true)
    (hEntryAlign : st0.rsp % 16 = 8)
    (hLeafRsp : stPre.rsp = st0.rsp)
    (hLeafRbp : stPre.rbp = st0.rbp)
    (hLeafCallee : ∀ r ∈ sysvCalleeSavedGprs, stPre.gpr r = st0.gpr r) :
    let stStd := execFramelessCallRet callee stPre site.gprArgs site.xmmArgs site.postOps retPc
    let stTail := execFramelessTailcall callee stPre site.gprArgs site.xmmArgs
    (marshalSysVArgs stPre site.gprArgs site.xmmArgs).rsp % 16 = 8 ∧
    stTail.retVal site.fnRetTy = stStd.retVal site.fnRetTy ∧
    stTail.rcHeap = stStd.rcHeap ∧
    totalRc stTail.rcHeap trackedObjs = totalRc stStd.rcHeap trackedObjs ∧
    stTail.rbp = st0.rbp ∧
    (∀ r ∈ sysvCalleeSavedGprs, stTail.gpr r = st0.gpr r) ∧
    stTail.rsp = st0.rsp + 8 ∧ stTail.rsp = stStd.rsp ∧ stTail.rsp % 16 = 0 := by
  rcases eligible_implies_preconds site hElig with ⟨hPostNil, hGprLe, hXmmLe⟩
  rcases marshalSysVArgs_regOnly_preserves stPre site.gprArgs site.xmmArgs hGprLe hXmmLe with
    ⟨hMrsp, hMrbp, _, _⟩
  refine ⟨by rw [hMrsp, hLeafRsp]; exact hEntryAlign, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · cases site.fnRetTy <;>
      simp [TcState.retVal, execFramelessTailcall, execFramelessCallRet, hPostNil,
            execPostCallOps, runSysVCallee, updReg_eq]
  · simp [execFramelessTailcall, execFramelessCallRet, hPostNil, execPostCallOps, runSysVCallee]
  · simp [execFramelessTailcall, execFramelessCallRet, hPostNil, execPostCallOps, runSysVCallee]
  · simp only [execFramelessTailcall, runSysVCallee, hMrbp, hLeafRbp]
  · intro r hr
    have hNeRax : r ≠ REG_RAX := by
      intro hEq; rw [hEq] at hr
      simp [sysvCalleeSavedGprs, REG_RAX, REG_RBX, REG_RBP, REG_R12, REG_R13, REG_R14, REG_R15] at hr
    have hNotArg : r ∉ sysvGprArgRegs := by
      intro hIn; exact (sysv_arg_callee_regs_disjoint.1 r hIn).1 hr
    simp only [execFramelessTailcall, runSysVCallee]
    rw [updReg_ne _ _ _ _ hNeRax]
    simp only [marshalSysVArgs]
    rw [loadArgRegs_outside _ _ _ r hNotArg]
    exact hLeafCallee r hr
  · simp only [execFramelessTailcall, runSysVCallee, hMrsp, hLeafRsp]
  · simp only [execFramelessTailcall, execFramelessCallRet, hPostNil, execPostCallOps,
               List.foldl_nil, runSysVCallee]
    omega
  · simp only [execFramelessTailcall, runSysVCallee, hMrsp, hLeafRsp]; omega

/--
info: 'ZedVerify.X64SchedTailcallSound.frameless_leaf_tailcall_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.X64SchedTailcallSound.frameless_leaf_tailcall_sound


/-! --- Part 2 Negative Controls: Pending `s1_rc_drop` Leak & `> 6` GPR Stack-Arg Corruption --- -/

/-- Simple pure SysV identity callee returning `rdi` in `rax`, `xmm0` in `xmm0`, and
    leaving `rcHeap` unchanged (used for concrete negative-control witnesses). -/
def idSysVCallee : SysVRegCallee where
  evalI64  := fun g _ _ => g REG_RDI
  evalF64  := fun _ x _ => x ⟨0, by decide⟩
  evalHeap := fun _ _ h => h
  argsOnly := by
    intro g1 g2 x1 x2 h hg hx
    exact ⟨hg REG_RDI (by simp [sysvGprArgRegs]),
           hx ⟨0, by decide⟩ (by simp [sysvXmmArgRegs]),
           rfl⟩

/-- **Negative Control 2b (`neg_tailcall_pending_rc_drop_leaks_heap`)**:
    A call site with a pending post-call Perceus `s1_rc_drop 1` on a live heap object
    (`rcHeap 1 = 1`):
    1. Is REJECTED fail-closed by `classifyTailcall` with `.skippedPostCallRcDrop`
       (`isTailcallEligible = false`);
    2. If an unsound pass ignores this check and rewrites to a sibling tail-call
       (dropping `postOps`), `s1_rc_drop 1` never runs:
       - Standard `call; s1_rc_drop 1; ret` frees object 1 (`rcHeap 1 = 0`, `totalRc = 0`);
       - Unsound tail-call LEAKS object 1 (`rcHeap 1 = 1`, `totalRc = 1 > 0`)! -/
theorem neg_tailcall_pending_rc_drop_leaks_heap :
    let site : CallSiteSpec := {
      cryptosafe    := false,
      isIndirect    := false,
      returnsResult := true,
      postOps       := [.s1RcDrop 1],
      gprArgs       := [42],
      xmmArgs       := [],
      callRetTy     := .i64,
      fnRetTy       := .i64
    }
    let initHeap : Nat → Nat := fun id => if id == 1 then 1 else 0
    let st0 : TcState := {
      rsp := 1000, rbp := 2000,
      gpr := fun _ => 0, xmm := fun _ => 0,
      stack := fun _ => 0, rcHeap := initHeap
    }
    let stPro := tcPrologue st0 [] 16
    let stStd := execStandardCallRet idSysVCallee stPro [] 16 site.gprArgs site.xmmArgs site.postOps 500
    let stUnsoundTail := execSiblingTailcall idSysVCallee stPro [] 16 site.gprArgs site.xmmArgs
    classifyTailcall site = .skippedPostCallRcDrop ∧
    isTailcallEligible site = false ∧
    stStd.rcHeap 1 = 0 ∧
    totalRc stStd.rcHeap [1] = 0 ∧
    stUnsoundTail.rcHeap 1 = 1 ∧
    totalRc stUnsoundTail.rcHeap [1] = 1 ∧
    stUnsoundTail.rcHeap 1 ≠ stStd.rcHeap 1 := by
  decide

/--
info: 'ZedVerify.X64SchedTailcallSound.neg_tailcall_pending_rc_drop_leaks_heap' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.X64SchedTailcallSound.neg_tailcall_pending_rc_drop_leaks_heap

/-- **Negative Control 2c (`neg_tailcall_gt6_gpr_args_breaks_stack_frame`)**:
    A call site passing `7 > 6` SysV GPR arguments (`[10, 20, 30, 40, 50, 60, 777]`,
    where argument #7 (`777`) MUST be passed on the stack at `[callee_entry_rsp + 8]`):
    1. Is REJECTED fail-closed by `classifyTailcall` with `.skippedTooManyGprArgs`
       (`isTailcallEligible = false`);
    2. Under standard `call`, `marshalSysVArgs` writes arg #7 (`777`) to caller's outgoing
       slot `[stPro.rsp + 0]`, `call` pushes `retPc` at `stPro.rsp - 8`, and the callee
       correctly reads `[calleeRsp + 8] = [stPro.rsp + 0] = 777`;
    3. Under an unsound sibling tail-call:
       - (3a) Tearing down the caller frame (`tcEpilogue`) shifts `rsp` back to `st0.rsp`,
         so the callee reads `[st0.rsp + 8] = 9999 ≠ 777` (corrupted 7th argument!);
       - (3b) Attempting to force arg #7 directly into `[st0.rsp + 8]` overwrites the
         caller's caller's stack frame slot (`9999 → 777`), breaking stack-frame isolation! -/
theorem neg_tailcall_gt6_gpr_args_breaks_stack_frame :
    let args7 : List Int := [10, 20, 30, 40, 50, 60, 777]
    let site : CallSiteSpec := {
      cryptosafe    := false,
      isIndirect    := false,
      returnsResult := true,
      postOps       := [],
      gprArgs       := args7,
      xmmArgs       := [],
      callRetTy     := .i64,
      fnRetTy       := .i64
    }
    -- Caller's caller owns `[st0.rsp + 8] = [1008] = 9999`
    let callerStack : Int → Int := writeStackWord (fun _ => 0) 1008 9999
    let st0 : TcState := {
      rsp := 1000, rbp := 2000,
      gpr := fun _ => 0, xmm := fun _ => 0,
      stack := callerStack, rcHeap := fun _ => 0
    }
    let stPro := tcPrologue st0 [] 16
    -- Standard call path: marshal writes arg #7 at `[stPro.rsp]`, `call` pushes retPc at `stPro.rsp - 8`
    let stMarshStd := marshalSysVArgs stPro args7 []
    let stdCalleeEntryRsp := stMarshStd.rsp - 8
    let stdCalleeEntryStack := writeStackWord stMarshStd.stack stdCalleeEntryRsp 500
    let stdCalleeSeesArg7 := stdCalleeEntryStack (stdCalleeEntryRsp + 8)
    -- Unsound tail-call path A: marshal into caller frame, then tear down frame + `jmp`
    let stUnsoundEpi := tcEpilogue stMarshStd [] 16
    let unsoundCalleeSeesArg7 := stUnsoundEpi.stack (stUnsoundEpi.rsp + 8)
    -- Unsound tail-call path B: clobber `[st0.rsp + 8]` directly to deliver arg #7
    let clobberedCallerStack := writeStackWord stUnsoundEpi.stack (st0.rsp + 8) 777
    classifyTailcall site = .skippedTooManyGprArgs ∧
    isTailcallEligible site = false ∧
    args7.length > SYSV_GPR_ARG_MAX ∧
    stdCalleeSeesArg7 = 777 ∧
    unsoundCalleeSeesArg7 = 9999 ∧
    unsoundCalleeSeesArg7 ≠ stdCalleeSeesArg7 ∧
    callerStack (st0.rsp + 8) = 9999 ∧
    clobberedCallerStack (st0.rsp + 8) = 777 ∧
    clobberedCallerStack (st0.rsp + 8) ≠ callerStack (st0.rsp + 8) := by
  decide

/--
info: 'ZedVerify.X64SchedTailcallSound.neg_tailcall_gt6_gpr_args_breaks_stack_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.X64SchedTailcallSound.neg_tailcall_gt6_gpr_args_breaks_stack_frame

end ZedVerify.X64SchedTailcallSound
