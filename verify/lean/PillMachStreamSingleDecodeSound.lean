/-
  Zero-Trust Lean 4.36.0 Formal Soundness Proof:
  Single-Decode Structured `[X64Inst]` (`MachStream`) Pipeline Fusion Soundness
  (`encode -> decode -> sched -> encode -> decode -> stlf -> encode` ≡ single-decode `MachStream`)

  Mirrors:
    - `zed/backend/x64_full/x64_machstream_fusion.zed`
    - `zed/backend/x64_full/x64_v4_pmu_opt_ext.zed`
    - `zed/backend/x64_full/inst.zed`
  Scope:
    1. Architectural x86-64 machine-state semantics (`MachState`, `X64Inst`, `execStream`, `SemEquiv`).
    2. General pipeline fusion theorems proving that whenever `decode (encode s) = some s`, fusing
       `encode -> decode -> sched -> encode -> decode -> stlf -> encode` (and any `k`-pass sequence
       such as `sched`, `stlf`, `const_slot_remat`, `copy_fwd`, `spill_dse`, `dead_reg_dce`,
       `drop_fallthrough_jmps`) into a single-decode, single-encode `MachStream` pass yields
       bit-identical output bytes and exact machine-state preservation, while reducing codec
       round-trips from `k` decodes to strictly `1`.
    3. Concrete prefix-free canonical x86-64 byte codec (`encodeStream`, `decodeStream`) with an
       inductive proof that `decodeStream (encodeStream s) = some s` for every instruction stream.
    4. Concrete dependency-respecting window scheduler (`Indep`, `ValidSchedPerm`) with a soundness
       proof for arbitrary sequences of adjacent independent swaps.
    5. Concrete machine STLF (`StlfCache`, `stlfStep`, `stlfStream`) with a mechanized cache-validity
       invariant proving exact `MachState` preservation (GPRs, XMMs, memory, and `flagZ`).
    6. End-to-end concrete composition, `@cryptosafe` verbatim skip theorem, and exact branch/reloc
       offset remapping arithmetic.
    7. Five explicit negative-control counterexample theorems proving soundness breaks when
       `decode (encode s) = some s`, RAW independence, register pruning, memory-alias pruning, or
       `@cryptosafe` gating are violated.

  Standalone (zero imports beyond Lean 4 `Init`), zero-trust checked with:
    lean --trust=0 -DwarningAsError=true verify/lean/PillMachStreamSingleDecodeSound.lean
-/

namespace ZedVerify.PillMachStreamSingleDecodeSound

abbrev W64 := BitVec 64
abbrev Disp32 := BitVec 32
abbrev Reg := Fin 16
abbrev XmmReg := Fin 16
abbrev ByteBuf := List UInt8

def regRax : Reg := ⟨0, by decide⟩
def regRsp : Reg := ⟨4, by decide⟩
def regRbp : Reg := ⟨5, by decide⟩

/-! ## Part 1: Architectural x86-64 Machine State & Instruction Semantics -/

structure MachState where
  gpr : Reg → W64
  xmm : XmmReg → W64
  mem : Nat → W64
  flagZ : Bool

def setGpr (st : MachState) (r : Reg) (v : W64) : MachState :=
  { st with gpr := fun k => if k == r then v else st.gpr k }

def setXmm (st : MachState) (x : XmmReg) (v : W64) : MachState :=
  { st with xmm := fun k => if k == x then v else st.xmm k }

def setMem (st : MachState) (a : Nat) (v : W64) : MachState :=
  { st with mem := fun k => if k == a then v else st.mem k }

/-- Canonical structured x86-64 machine instructions (`X64Inst`) mirroring `inst.zed`. -/
inductive X64Inst where
  | nop
  | movRR (dst src : Reg)
  | movRI (dst : Reg) (imm : W64)
  | addRR (dst src : Reg)
  | subRR (dst src : Reg)
  | xorRR (dst src : Reg)
  | loadMem (dst base : Reg) (disp : Disp32)
  | storeMem (base src : Reg) (disp : Disp32)
  | storeZeroMem (base : Reg) (disp : Disp32)
  | movsdRR (dst src : XmmReg)
  | movsdLoad (dst : XmmReg) (base : Reg) (disp : Disp32)
  | movsdStore (base : Reg) (src : XmmReg) (disp : Disp32)
  | barrier
  deriving Repr, DecidableEq

/-- Effective address calculation: `gpr[base] + disp32`. -/
def effAddr (st : MachState) (base : Reg) (disp : Disp32) : Nat :=
  (st.gpr base).toNat + disp.toNat

/-- Single-instruction architectural step semantics. -/
def execInst (st : MachState) : X64Inst → MachState
  | .nop => st
  | .movRR dst src => setGpr st dst (st.gpr src)
  | .movRI dst imm => setGpr st dst imm
  | .addRR dst src =>
      let res := st.gpr dst + st.gpr src
      { setGpr st dst res with flagZ := (res == 0#64) }
  | .subRR dst src =>
      let res := st.gpr dst - st.gpr src
      { setGpr st dst res with flagZ := (res == 0#64) }
  | .xorRR dst src =>
      let res := st.gpr dst ^^^ st.gpr src
      { setGpr st dst res with flagZ := (res == 0#64) }
  | .loadMem dst base disp =>
      setGpr st dst (st.mem (effAddr st base disp))
  | .storeMem base src disp =>
      setMem st (effAddr st base disp) (st.gpr src)
  | .storeZeroMem base disp =>
      setMem st (effAddr st base disp) 0#64
  | .movsdRR dst src =>
      setXmm st dst (st.xmm src)
  | .movsdLoad dst base disp =>
      setXmm st dst (st.mem (effAddr st base disp))
  | .movsdStore base src disp =>
      setMem st (effAddr st base disp) (st.xmm src)
  | .barrier => st

/-- Multi-instruction sequential execution over a structured `MachStream` (`List X64Inst`). -/
def execStream (st : MachState) : List X64Inst → MachState
  | [] => st
  | i :: is => execStream (execInst st i) is

theorem execStream_nil (st : MachState) : execStream st [] = st := rfl

theorem execStream_cons (st : MachState) (i : X64Inst) (is : List X64Inst) :
    execStream st (i :: is) = execStream (execInst st i) is := rfl

theorem execStream_append (st : MachState) (s1 s2 : List X64Inst) :
    execStream st (s1 ++ s2) = execStream (execStream st s1) s2 := by
  induction s1 generalizing st with
  | nil => rfl
  | cons i is ih =>
      simp only [List.cons_append, execStream_cons]
      exact ih (execInst st i)

/-- Exact machine-state semantic equivalence between two `X64Inst` streams. -/
def SemEquiv (s1 s2 : List X64Inst) : Prop :=
  ∀ st : MachState, execStream st s1 = execStream st s2

theorem SemEquiv.refl (s : List X64Inst) : SemEquiv s s :=
  fun _ => rfl

theorem SemEquiv.symm {s1 s2 : List X64Inst} (h : SemEquiv s1 s2) : SemEquiv s2 s1 :=
  fun st => (h st).symm

theorem SemEquiv.trans {s1 s2 s3 : List X64Inst}
    (h12 : SemEquiv s1 s2) (h23 : SemEquiv s2 s3) : SemEquiv s1 s3 :=
  fun st => (h12 st).trans (h23 st)

theorem SemEquiv.append_congr {a1 a2 b1 b2 : List X64Inst}
    (ha : SemEquiv a1 a2) (hb : SemEquiv b1 b2) : SemEquiv (a1 ++ b1) (a2 ++ b2) := by
  intro st
  rw [execStream_append, execStream_append, ha st, hb (execStream st a2)]

/-! ## Part 2: Codec Abstraction & Single-Decode Pipeline Fusion Theorems -/

/-- Abstract x86-64 machine-code codec pairing an encoder and decoder on `ByteBuf`. -/
structure MachCodec where
  encode : List X64Inst → ByteBuf
  decode : ByteBuf → Option (List X64Inst)

/-- Exact canonical round-trip precondition: `decode (encode s) = some s`. -/
def CodecRoundTrip (c : MachCodec) : Prop :=
  ∀ s : List X64Inst, c.decode (c.encode s) = some s

/-- Byte-level machine execution semantics induced by a codec. -/
def execBytes (c : MachCodec) (b : ByteBuf) (st : MachState) : Option MachState :=
  match c.decode b with
  | none => none
  | some s => some (execStream st s)

/-- Unfused multi-roundtrip pipeline:
    `encode -> decode -> sched -> encode -> decode -> stlf -> encode`. -/
def unfusedPipeline (c : MachCodec)
    (sched stlf : List X64Inst → List X64Inst) (s : List X64Inst) : Option ByteBuf :=
  let b0 := c.encode s
  match c.decode b0 with
  | none => none
  | some s1 =>
      let b1 := c.encode (sched s1)
      match c.decode b1 with
      | none => none
      | some s2 => some (c.encode (stlf s2))

/-- Fused single-decode structured `MachStream` pipeline (from an initial stream):
    runs `sched` then `stlf` directly on `[X64Inst]` and encodes once. -/
def fusedPipeline (c : MachCodec)
    (sched stlf : List X64Inst → List X64Inst) (s : List X64Inst) : ByteBuf :=
  c.encode (stlf (sched s))

/-- Unfused pipeline starting from raw input bytes `b`:
    `decode -> sched -> encode -> decode -> stlf -> encode`. -/
def unfusedFromBytes (c : MachCodec)
    (sched stlf : List X64Inst → List X64Inst) (b : ByteBuf) : Option ByteBuf :=
  match c.decode b with
  | none => none
  | some s1 =>
      let b1 := c.encode (sched s1)
      match c.decode b1 with
      | none => none
      | some s2 => some (c.encode (stlf s2))

/-- Fused single-decode `MachStream` pipeline starting from raw input bytes `b`:
    `decode -> sched -> stlf -> encode` (1 decode, 1 encode). -/
def fusedFromBytes (c : MachCodec)
    (sched stlf : List X64Inst → List X64Inst) (b : ByteBuf) : Option ByteBuf :=
  match c.decode b with
  | none => none
  | some s => some (c.encode (stlf (sched s)))

/-- **Core Fusion Theorem (Stream Entry)**:
    Whenever `decode (encode s) = some s`, fusing
    `encode -> decode -> sched -> encode -> decode -> stlf -> encode` into single-decode
    `MachStream` produces bit-for-bit identical machine-code bytes. -/
theorem pipeline_fusion_exact_bytes (c : MachCodec) (hrt : CodecRoundTrip c)
    (sched stlf : List X64Inst → List X64Inst) (s : List X64Inst) :
    unfusedPipeline c sched stlf s = some (fusedPipeline c sched stlf s) := by
  simp only [unfusedPipeline, fusedPipeline, hrt s, hrt (sched s)]

/-- **Core Fusion Theorem (Raw-Bytes Entry)**:
    Starting from any raw `ByteBuf` (valid or malformed), whenever `CodecRoundTrip c` holds,
    the unfused `decode -> sched -> encode -> decode -> stlf -> encode` pipeline and the fused
    single-decode `decode -> sched -> stlf -> encode` pipeline agree identically. -/
theorem pipeline_fusion_from_bytes_exact (c : MachCodec) (hrt : CodecRoundTrip c)
    (sched stlf : List X64Inst → List X64Inst) (b : ByteBuf) :
    unfusedFromBytes c sched stlf b = fusedFromBytes c sched stlf b := by
  unfold unfusedFromBytes fusedFromBytes
  cases hdec : c.decode b with
  | none => rfl
  | some s1 => simp [hrt (sched s1)]

/-- **Machine-State Semantic Preservation under Pipeline Fusion**:
    If `CodecRoundTrip c` and both `sched` and `stlf` preserve `SemEquiv`, then executing the
    bytes emitted by the fused single-decode `MachStream` pipeline yields the exact same
    `MachState` as executing the original stream `s` AND the exact same `MachState` as the
    unfused multi-roundtrip pipeline. -/
theorem pipeline_fusion_preserves_machine_state (c : MachCodec) (hrt : CodecRoundTrip c)
    (sched stlf : List X64Inst → List X64Inst)
    (hsched : ∀ s, SemEquiv s (sched s))
    (hstlf : ∀ s, SemEquiv s (stlf s))
    (s : List X64Inst) (st : MachState) :
    execBytes c (fusedPipeline c sched stlf s) st = some (execStream st s) ∧
    (unfusedPipeline c sched stlf s).bind (fun b => execBytes c b st) =
      some (execStream st s) := by
  have hfused : execBytes c (fusedPipeline c sched stlf s) st = some (execStream st s) := by
    simp only [execBytes, fusedPipeline, hrt (stlf (sched s))]
    congr 1
    exact ((hsched s).trans (hstlf (sched s)) st).symm
  refine ⟨hfused, ?_⟩
  rw [pipeline_fusion_exact_bytes c hrt sched stlf s]
  exact hfused

/-- General `k`-pass unfused pipeline interleaving `encode -> decode` between every pass
    (modeling `sched`, `stlf`, `const_slot_remat`, `copy_fwd`, `spill_dse`, `dead_reg_dce`,
    `drop_fallthrough_jmps` in `x64_machstream_fusion.zed`). -/
def unfusedMultiPass (c : MachCodec) :
    List (List X64Inst → List X64Inst) → ByteBuf → Option ByteBuf
  | [], b => some b
  | p :: ps, b =>
      match c.decode b with
      | none => none
      | some s => unfusedMultiPass c ps (c.encode (p s))

/-- General `k`-pass fused single-decode `MachStream` pipeline:
    decodes once, folds all passes on `[X64Inst]`, and encodes once. -/
def fusedMultiPass (c : MachCodec)
    (passes : List (List X64Inst → List X64Inst)) (b : ByteBuf) : Option ByteBuf :=
  match passes with
  | [] => some b
  | _ :: _ =>
      match c.decode b with
      | none => none
      | some s => some (c.encode (passes.foldl (fun acc p => p acc) s))

private theorem unfusedMultiPass_from_encoded (c : MachCodec) (hrt : CodecRoundTrip c)
    (ps : List (List X64Inst → List X64Inst)) (s : List X64Inst) :
    unfusedMultiPass c ps (c.encode s) =
      some (c.encode (ps.foldl (fun acc p => p acc) s)) := by
  induction ps generalizing s with
  | nil => rfl
  | cons p ps ih =>
      simp only [unfusedMultiPass, List.foldl_cons, hrt s]
      exact ih (p s)

/-- **Inductive `k`-Pass Fusion Theorem**:
    For any list of structured passes `passes`, whenever `CodecRoundTrip c`, fusing all `k`
    passes into a single-decode, single-encode `MachStream` yields the exact same `Option ByteBuf`
    as running `k` separate `decode -> pass -> encode` stages. -/
theorem pipeline_fusion_general_n_passes (c : MachCodec) (hrt : CodecRoundTrip c)
    (passes : List (List X64Inst → List X64Inst)) (b : ByteBuf) :
    unfusedMultiPass c passes b = fusedMultiPass c passes b := by
  cases passes with
  | nil => rfl
  | cons p ps =>
      simp only [unfusedMultiPass, fusedMultiPass, List.foldl_cons]
      cases hdec : c.decode b with
      | none => rfl
      | some s => exact unfusedMultiPass_from_encoded c hrt ps (p s)

/-- **Inductive `k`-Pass Semantic Preservation**:
    If every pass in `passes` preserves `SemEquiv`, then `passes.foldl` preserves `SemEquiv`. -/
theorem foldl_passes_sem_equiv (passes : List (List X64Inst → List X64Inst))
    (hsound : ∀ p ∈ passes, ∀ s, SemEquiv s (p s)) (s : List X64Inst) :
    SemEquiv s (passes.foldl (fun acc p => p acc) s) := by
  induction passes generalizing s with
  | nil => exact SemEquiv.refl s
  | cons p ps ih =>
      simp only [List.foldl_cons]
      have hp : SemEquiv s (p s) := hsound p (List.Mem.head ps) s
      have hps : ∀ q ∈ ps, ∀ t, SemEquiv t (q t) :=
        fun q hq => hsound q (List.Mem.tail p hq)
      exact hp.trans (ih hps (p s))

/-- **Decode/Encode Cost Arithmetic Theorem**:
    For `k ≥ 1` passes (e.g., `k = 7` in `x64_machstream_optimize_unit`), the unfused pipeline
    executes `k` decodes and `k` encodes, while fused `MachStream` executes strictly `1` decode
    and `1` encode, saving `k - 1` full codec round-trips. -/
theorem fusion_codec_savings (k : Nat) (hk : 1 ≤ k) :
    let unfusedDecodes := k
    let unfusedEncodes := k
    let fusedDecodes := 1
    let fusedEncodes := 1
    fusedDecodes + (k - 1) = unfusedDecodes ∧
    fusedEncodes + (k - 1) = unfusedEncodes ∧
    fusedDecodes ≤ unfusedDecodes := by
  omega

/-! ## Part 3: Concrete Canonical `X64Inst` Byte Codec & Inductive Round-Trip Proof -/

private theorem uint8_toNat_ofNat_mod (n : Nat) :
    (UInt8.ofNat n).toNat = n % 256 := by
  rfl

private theorem uint8_toNat_ofNat_lt (n : Nat) (hn : n < 256) :
    (UInt8.ofNat n).toNat = n := by
  rw [uint8_toNat_ofNat_mod]
  exact Nat.mod_eq_of_lt hn

def encodeU32 (d : Disp32) : ByteBuf :=
  let n := d.toNat
  [ UInt8.ofNat (n % 256),
    UInt8.ofNat ((n / 256) % 256),
    UInt8.ofNat ((n / 65536) % 256),
    UInt8.ofNat ((n / 16777216) % 256) ]

def decodeU32 : ByteBuf → Option (Disp32 × ByteBuf)
  | b0 :: b1 :: b2 :: b3 :: rest =>
      let n := b0.toNat + 256 * (b1.toNat + 256 * (b2.toNat + 256 * b3.toNat))
      some (BitVec.ofNat 32 n, rest)
  | _ => none

theorem decodeU32_encodeU32 (d : Disp32) (rest : ByteBuf) :
    decodeU32 (encodeU32 d ++ rest) = some (d, rest) := by
  simp only [encodeU32, List.cons_append, List.nil_append, decodeU32]
  congr 1
  refine Prod.ext ?_ rfl
  apply BitVec.eq_of_toNat_eq
  have hd : d.toNat < 2 ^ 32 := d.isLt
  simp only [BitVec.toNat_ofNat, uint8_toNat_ofNat_mod]
  omega

def encodeU64 (w : W64) : ByteBuf :=
  let lo : Disp32 := BitVec.ofNat 32 (w.toNat % 4294967296)
  let hi : Disp32 := BitVec.ofNat 32 (w.toNat / 4294967296)
  encodeU32 lo ++ encodeU32 hi

def decodeU64 (b : ByteBuf) : Option (W64 × ByteBuf) :=
  match decodeU32 b with
  | none => none
  | some (lo, r1) =>
      match decodeU32 r1 with
      | none => none
      | some (hi, r2) =>
          some (BitVec.ofNat 64 (lo.toNat + 4294967296 * hi.toNat), r2)

theorem decodeU64_encodeU64 (w : W64) (rest : ByteBuf) :
    decodeU64 (encodeU64 w ++ rest) = some (w, rest) := by
  simp only [encodeU64, decodeU64, List.append_assoc, decodeU32_encodeU32]
  congr 1
  refine Prod.ext ?_ rfl
  apply BitVec.eq_of_toNat_eq
  have hw : w.toNat < 2 ^ 64 := w.isLt
  simp only [BitVec.toNat_ofNat]
  omega

def encodeReg (r : Reg) : UInt8 := UInt8.ofNat r.val

def decodeReg (b : UInt8) : Option Reg :=
  if h : b.toNat < 16 then some ⟨b.toNat, h⟩ else none

theorem decodeReg_encodeReg (r : Reg) : decodeReg (encodeReg r) = some r := by
  unfold decodeReg encodeReg
  have hr : r.val < 16 := r.isLt
  have hnat : (UInt8.ofNat r.val).toNat = r.val :=
    uint8_toNat_ofNat_lt r.val (by omega)
  split
  · congr 1
    exact Fin.ext hnat
  · omega

/-- Canonical prefix-free single-instruction encoder (`X64Inst -> ByteBuf`). -/
def encodeInst : X64Inst → ByteBuf
  | .nop => [0]
  | .movRR dst src => [1, encodeReg dst, encodeReg src]
  | .movRI dst imm => [2, encodeReg dst] ++ encodeU64 imm
  | .addRR dst src => [3, encodeReg dst, encodeReg src]
  | .subRR dst src => [4, encodeReg dst, encodeReg src]
  | .xorRR dst src => [5, encodeReg dst, encodeReg src]
  | .loadMem dst base disp => [6, encodeReg dst, encodeReg base] ++ encodeU32 disp
  | .storeMem base src disp => [7, encodeReg base, encodeReg src] ++ encodeU32 disp
  | .storeZeroMem base disp => [8, encodeReg base] ++ encodeU32 disp
  | .movsdRR dst src => [9, encodeReg dst, encodeReg src]
  | .movsdLoad dst base disp => [10, encodeReg dst, encodeReg base] ++ encodeU32 disp
  | .movsdStore base src disp => [11, encodeReg base, encodeReg src] ++ encodeU32 disp
  | .barrier => [12]

/-- Canonical prefix-free single-instruction decoder (`ByteBuf -> Option (X64Inst × ByteBuf)`). -/
def decodeInst : ByteBuf → Option (X64Inst × ByteBuf)
  | 0 :: rest => some (.nop, rest)
  | 1 :: bd :: bs :: rest => do
      let d ← decodeReg bd; let s ← decodeReg bs; pure (.movRR d s, rest)
  | 2 :: bd :: rest => do
      let d ← decodeReg bd; let (imm, r1) ← decodeU64 rest; pure (.movRI d imm, r1)
  | 3 :: bd :: bs :: rest => do
      let d ← decodeReg bd; let s ← decodeReg bs; pure (.addRR d s, rest)
  | 4 :: bd :: bs :: rest => do
      let d ← decodeReg bd; let s ← decodeReg bs; pure (.subRR d s, rest)
  | 5 :: bd :: bs :: rest => do
      let d ← decodeReg bd; let s ← decodeReg bs; pure (.xorRR d s, rest)
  | 6 :: bd :: bb :: rest => do
      let d ← decodeReg bd; let b ← decodeReg bb
      let (disp, r1) ← decodeU32 rest; pure (.loadMem d b disp, r1)
  | 7 :: bb :: bs :: rest => do
      let b ← decodeReg bb; let s ← decodeReg bs
      let (disp, r1) ← decodeU32 rest; pure (.storeMem b s disp, r1)
  | 8 :: bb :: rest => do
      let b ← decodeReg bb; let (disp, r1) ← decodeU32 rest; pure (.storeZeroMem b disp, r1)
  | 9 :: bd :: bs :: rest => do
      let d ← decodeReg bd; let s ← decodeReg bs; pure (.movsdRR d s, rest)
  | 10 :: bd :: bb :: rest => do
      let d ← decodeReg bd; let b ← decodeReg bb
      let (disp, r1) ← decodeU32 rest; pure (.movsdLoad d b disp, r1)
  | 11 :: bb :: bs :: rest => do
      let b ← decodeReg bb; let s ← decodeReg bs
      let (disp, r1) ← decodeU32 rest; pure (.movsdStore b s disp, r1)
  | 12 :: rest => some (.barrier, rest)
  | _ => none

theorem decodeInst_encodeInst (i : X64Inst) (rest : ByteBuf) :
    decodeInst (encodeInst i ++ rest) = some (i, rest) := by
  cases i <;>
    simp [encodeInst, decodeInst, decodeReg_encodeReg, decodeU32_encodeU32, decodeU64_encodeU64]

theorem encodeInst_nonempty (i : X64Inst) : 0 < (encodeInst i).length := by
  cases i <;> simp [encodeInst]

/-- Stream encoder: concatenates canonical encodings of all instructions. -/
def encodeStream : List X64Inst → ByteBuf
  | [] => []
  | i :: is => encodeInst i ++ encodeStream is

/-- Structurally terminating fuel-bounded stream decoder (fuel = `b.length`). -/
def decodeStreamAux : Nat → ByteBuf → Option (List X64Inst)
  | _, [] => some []
  | 0, _ :: _ => none
  | fuel + 1, b =>
      match decodeInst b with
      | none => none
      | some (i, rest) =>
          match decodeStreamAux fuel rest with
          | none => none
          | some is => some (i :: is)

def decodeStream (b : ByteBuf) : Option (List X64Inst) :=
  decodeStreamAux b.length b

private theorem decodeStreamAux_encodeStream (s : List X64Inst) (fuel : Nat)
    (hfuel : (encodeStream s).length ≤ fuel) :
    decodeStreamAux fuel (encodeStream s) = some s := by
  induction s generalizing fuel with
  | nil =>
      cases fuel <;> rfl
  | cons i is ih =>
      have hpos : 0 < (encodeInst i).length := encodeInst_nonempty i
      have hlen : (encodeStream (i :: is)).length =
          (encodeInst i).length + (encodeStream is).length := by
        simp [encodeStream]
      cases fuel with
      | zero => omega
      | succ f =>
          have hcons : encodeStream (i :: is) = encodeInst i ++ encodeStream is := rfl
          have hne : encodeStream (i :: is) ≠ [] := by
            intro h
            have h0 : (encodeStream (i :: is)).length = 0 := by rw [h]; rfl
            omega
          cases hbuf : encodeStream (i :: is) with
          | nil => exact absurd hbuf hne
          | cons hd tl =>
              simp only [decodeStreamAux]
              rw [← hbuf, hcons, decodeInst_encodeInst]
              have hrest : (encodeStream is).length ≤ f := by omega
              simp only [ih f hrest]

def canonicalCodec : MachCodec :=
  { encode := encodeStream, decode := decodeStream }

/-- **Concrete Canonical Codec Round-Trip Theorem**:
    `decodeStream (encodeStream s) = some s` holds for every `X64Inst` stream `s`. -/
theorem canonicalCodec_round_trip : CodecRoundTrip canonicalCodec := by
  intro s
  exact decodeStreamAux_encodeStream s (encodeStream s).length (Nat.le_refl _)

/-! ## Part 4: Concrete Dependency-Respecting Window Scheduler (`sched`) Soundness -/

def gprReads : X64Inst → List Reg
  | .nop => []
  | .movRR _ src => [src]
  | .movRI _ _ => []
  | .addRR dst src => [dst, src]
  | .subRR dst src => [dst, src]
  | .xorRR dst src => [dst, src]
  | .loadMem _ base _ => [base]
  | .storeMem base src _ => [base, src]
  | .storeZeroMem base _ => [base]
  | .movsdRR _ _ => []
  | .movsdLoad _ base _ => [base]
  | .movsdStore base _ _ => [base]
  | .barrier => []

def gprWrites : X64Inst → List Reg
  | .nop => []
  | .movRR dst _ => [dst]
  | .movRI dst _ => [dst]
  | .addRR dst _ => [dst]
  | .subRR dst _ => [dst]
  | .xorRR dst _ => [dst]
  | .loadMem dst _ _ => [dst]
  | .storeMem _ _ _ => []
  | .storeZeroMem _ _ => []
  | .movsdRR _ _ => []
  | .movsdLoad _ _ _ => []
  | .movsdStore _ _ _ => []
  | .barrier => []

def xmmReads : X64Inst → List XmmReg
  | .movsdRR _ src => [src]
  | .movsdStore _ src _ => [src]
  | _ => []

def xmmWrites : X64Inst → List XmmReg
  | .movsdRR dst _ => [dst]
  | .movsdLoad dst _ _ => [dst]
  | _ => []

def readsMem : X64Inst → Bool
  | .loadMem _ _ _ | .movsdLoad _ _ _ => true
  | _ => false

def writesMem : X64Inst → Bool
  | .storeMem _ _ _ | .storeZeroMem _ _ | .movsdStore _ _ _ => true
  | _ => false

def writesFlags : X64Inst → Bool
  | .addRR _ _ | .subRR _ _ | .xorRR _ _ => true
  | _ => false

def isBarrier : X64Inst → Bool
  | .barrier => true
  | _ => false

def disjointList [DecidableEq α] (xs ys : List α) : Prop :=
  ∀ x, x ∈ xs → x ∉ ys

/-- Architectural independence relation between two `X64Inst`s (no RAW, WAR, WAW on GPR/XMM,
    no memory-ordering conflict, no dual-flag overwrite conflict, and neither is a barrier). -/
structure Indep (a b : X64Inst) : Prop where
  noBarrierA : isBarrier a = false
  noBarrierB : isBarrier b = false
  noRawGpr : disjointList (gprWrites a) (gprReads b)
  noWarGpr : disjointList (gprReads a) (gprWrites b)
  noWawGpr : disjointList (gprWrites a) (gprWrites b)
  noRawXmm : disjointList (xmmWrites a) (xmmReads b)
  noWarXmm : disjointList (xmmReads a) (xmmWrites b)
  noWawXmm : disjointList (xmmWrites a) (xmmWrites b)
  noMemConflict : ¬ (writesMem a = true ∧ (readsMem b = true ∨ writesMem b = true)) ∧
                  ¬ (writesMem b = true ∧ (readsMem a = true ∨ writesMem a = true))
  noFlagConflict : ¬ (writesFlags a = true ∧ writesFlags b = true)

private theorem gpr_setGpr_ne (st : MachState) {r k : Reg} (hne : k ≠ r) (v : W64) :
    (setGpr st r v).gpr k = st.gpr k := by
  simp [setGpr, hne]

private theorem effAddr_setGpr_ne (st : MachState) {r base : Reg} (hne : base ≠ r)
    (v : W64) (disp : Disp32) :
    effAddr (setGpr st r v) base disp = effAddr st base disp := by
  simp [effAddr, gpr_setGpr_ne st hne v]

/-- **Adjacent Independent Swap Soundness**:
    Swapping any two architecturally independent `X64Inst`s preserves exact `MachState`
    (all 16 GPRs, all 16 XMMs, all memory addresses, and `flagZ`). -/
theorem indep_swap_sound (a b : X64Inst) (hind : Indep a b) :
    SemEquiv [a, b] [b, a] := by
  intro st
  simp only [execStream_cons, execStream_nil]
  have hba := hind.noBarrierA
  have hbb := hind.noBarrierB
  have hfl := hind.noFlagConflict
  have hmc := hind.noMemConflict
  have hraw := hind.noRawGpr
  have hwar := hind.noWarGpr
  have hwaw := hind.noWawGpr
  have hrawX := hind.noRawXmm
  have hwarX := hind.noWarXmm
  have hwawX := hind.noWawXmm
  cases a <;> cases b <;>
    simp only [isBarrier, writesFlags, readsMem, writesMem] at hba hbb hfl hmc <;>
    first
    | contradiction
    | (exfalso; exact hfl ⟨rfl, rfl⟩)
    | (exfalso; exact hmc.1 ⟨rfl, Or.inl rfl⟩)
    | (exfalso; exact hmc.1 ⟨rfl, Or.inr rfl⟩)
    | (exfalso; exact hmc.2 ⟨rfl, Or.inl rfl⟩)
    | (exfalso; exact hmc.2 ⟨rfl, Or.inr rfl⟩)
    | (simp only [gprReads, gprWrites, xmmReads, xmmWrites, disjointList, List.mem_cons,
                  List.not_mem_nil, or_false, forall_eq, forall_eq_or_imp, not_or]
         at hraw hwar hwaw hrawX hwarX hwawX
       cases st
       simp only [execInst, effAddr, setGpr, setXmm, setMem, MachState.mk.injEq]
       try (
         refine ⟨?_, ?_, ?_, ?_⟩ <;>
         (try funext k) <;>
         simp only [beq_iff_eq] <;>
         grind))

/-- Inductive relation capturing any schedule produced by zero or more adjacent independent swaps
    within a basic block / window (mirroring `schedule_decoded_indices`). -/
inductive ValidSchedPerm : List X64Inst → List X64Inst → Prop where
  | refl (s : List X64Inst) : ValidSchedPerm s s
  | swap (pre suf : List X64Inst) (a b : X64Inst) (hind : Indep a b) :
      ValidSchedPerm (pre ++ [a, b] ++ suf) (pre ++ [b, a] ++ suf)
  | trans {s1 s2 s3 : List X64Inst} :
      ValidSchedPerm s1 s2 → ValidSchedPerm s2 s3 → ValidSchedPerm s1 s3

/-- **Window Scheduler Soundness Theorem**:
    Every instruction reordering in `ValidSchedPerm` preserves exact `MachState` semantics. -/
theorem valid_sched_perm_sound {s1 s2 : List X64Inst} (hp : ValidSchedPerm s1 s2) :
    SemEquiv s1 s2 := by
  induction hp with
  | refl s => exact SemEquiv.refl s
  | swap pre suf a b hind =>
      exact SemEquiv.append_congr
        (SemEquiv.append_congr (SemEquiv.refl pre) (indep_swap_sound a b hind))
        (SemEquiv.refl suf)
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

/-! ## Part 5: Concrete Machine STLF (`stlf`) Soundness & Cache Invariant -/

/-- A cached GPR store-to-load forwarding entry `(base, disp, valReg)`:
    `valReg = none` models `#zero_tag` from `store_zero_mem`; `valReg = some r` models GPR `r`. -/
structure CacheEntry where
  base : Reg
  disp : Disp32
  valReg : Option Reg
  deriving Repr, DecidableEq

abbrev StlfCache := List CacheEntry

def cacheVal (st : MachState) : Option Reg → W64
  | none => 0#64
  | some r => st.gpr r

/-- Semantic validity invariant for `StlfCache` relative to a concrete `MachState`:
    every cached `(base, disp, valReg)` entry agrees with live memory and register values. -/
def CacheValid (st : MachState) (c : StlfCache) : Prop :=
  ∀ e ∈ c, st.mem (effAddr st e.base e.disp) = cacheVal st e.valReg

def cacheLookup (c : StlfCache) (base : Reg) (disp : Disp32) : Option (Option Reg) :=
  match c with
  | [] => none
  | e :: rest =>
      if e.base == base && e.disp == disp then some e.valReg
      else cacheLookup rest base disp

theorem cacheLookup_sound {st : MachState} {c : StlfCache} {base : Reg} {disp : Disp32}
    {val : Option Reg} (hv : CacheValid st c) (hl : cacheLookup c base disp = some val) :
    st.mem (effAddr st base disp) = cacheVal st val := by
  induction c with
  | nil => simp [cacheLookup] at hl
  | cons e rest ih =>
      simp only [cacheLookup] at hl
      cases hm : (e.base == base && e.disp == disp) with
      | true =>
          simp only [hm, ↓reduceIte, Option.some.injEq] at hl
          subst hl
          simp only [Bool.and_eq_true, beq_iff_eq] at hm
          have he := hv e (List.Mem.head rest)
          rw [hm.1, hm.2] at he
          exact he
      | false =>
          simp only [hm, Bool.false_eq_true, ↓reduceIte] at hl
          exact ih (fun x hx => hv x (List.Mem.tail e hx)) hl

/-- Prunes every cache entry whose `base` or cached `valReg` equals the overwritten GPR `r`. -/
def pruneGpr (c : StlfCache) (r : Reg) : StlfCache :=
  c.filter (fun e => e.base != r && e.valReg != some r)

theorem cacheValid_setGpr {st : MachState} {c : StlfCache} (hv : CacheValid st c)
    (r : Reg) (v : W64) :
    CacheValid (setGpr st r v) (pruneGpr c r) := by
  intro e he
  simp only [pruneGpr, List.mem_filter, Bool.and_eq_true, bne_iff_ne] at he
  obtain ⟨hmem, hbase, hval⟩ := he
  have hold := hv e hmem
  rw [effAddr_setGpr_ne st hbase v e.disp]
  change st.mem (effAddr st e.base e.disp) = _
  rw [hold]
  cases hvr : e.valReg with
  | none => rfl
  | some vr =>
      have hne : vr ≠ r := by
        intro heq; subst heq; exact hval hvr
      exact (gpr_setGpr_ne st hne v).symm

theorem cacheValid_setGpr_flags {st : MachState} {c : StlfCache} (hv : CacheValid st c)
    (r : Reg) (v : W64) (fz : Bool) :
    CacheValid { setGpr st r v with flagZ := fz } (pruneGpr c r) := by
  exact cacheValid_setGpr hv r v

theorem cacheValid_setXmm {st : MachState} {c : StlfCache} (hv : CacheValid st c)
    (x : XmmReg) (v : W64) :
    CacheValid (setXmm st x v) c :=
  hv

/-- Concrete single-instruction STLF transfer + rewrite step
    (mirroring `ms_stlf_step` in `x64_machstream_fusion.zed`).
    On any memory store, conservatively clears potentially-aliasing cache entries before inserting
    the new exact `(base, disp, valReg)` fact. -/
def stlfStep (c : StlfCache) (i : X64Inst) : StlfCache × X64Inst :=
  match i with
  | .nop => (c, .nop)
  | .movRR dst src =>
      if dst == src then (c, .nop)
      else (pruneGpr c dst, .movRR dst src)
  | .movRI dst imm =>
      (pruneGpr c dst, .movRI dst imm)
  | .addRR dst src =>
      (pruneGpr c dst, .addRR dst src)
  | .subRR dst src =>
      (pruneGpr c dst, .subRR dst src)
  | .xorRR dst src =>
      (pruneGpr c dst, .xorRR dst src)
  | .loadMem dst base disp =>
      match cacheLookup c base disp with
      | some none =>
          let c1 := pruneGpr c dst
          let c2 := if dst != base then { base := base, disp := disp, valReg := some dst } :: c1
                    else c1
          (c2, .movRI dst 0#64)
      | some (some hit) =>
          if hit == dst then (c, .nop)
          else
            let c1 := pruneGpr c dst
            let c2 := if dst != base then { base := base, disp := disp, valReg := some dst } :: c1
                      else c1
            (c2, .movRR dst hit)
      | none =>
          let c1 := pruneGpr c dst
          let c2 := if dst != base then { base := base, disp := disp, valReg := some dst } :: c1
                    else c1
          (c2, .loadMem dst base disp)
  | .storeMem base src disp =>
      if cacheLookup c base disp == some (some src) then (c, .nop)
      else ([{ base := base, disp := disp, valReg := some src }], .storeMem base src disp)
  | .storeZeroMem base disp =>
      if cacheLookup c base disp == some none then (c, .nop)
      else ([{ base := base, disp := disp, valReg := none }], .storeZeroMem base disp)
  | .movsdRR dst src =>
      if dst == src then (c, .nop)
      else (c, .movsdRR dst src)
  | .movsdLoad dst base disp =>
      (c, .movsdLoad dst base disp)
  | .movsdStore base src disp =>
      ([], .movsdStore base src disp)
  | .barrier =>
      ([], .barrier)

/-- Concrete STLF pass over an instruction stream. -/
def stlfStream (c : StlfCache) : List X64Inst → List X64Inst
  | [] => []
  | i :: is =>
      let (c', i') := stlfStep c i
      i' :: stlfStream c' is

private theorem setGpr_self (st : MachState) (r : Reg) :
    setGpr st r (st.gpr r) = st := by
  cases st
  simp only [setGpr, MachState.mk.injEq, and_true]
  funext k
  by_cases hk : k = r
  · subst hk; simp
  · simp [hk]

private theorem setXmm_self (st : MachState) (x : XmmReg) :
    setXmm st x (st.xmm x) = st := by
  cases st
  simp only [setXmm, MachState.mk.injEq, true_and, and_true]
  funext k
  by_cases hk : k = x
  · subst hk; simp
  · simp [hk]

private theorem setMem_self (st : MachState) (a : Nat) :
    setMem st a (st.mem a) = st := by
  cases st
  simp only [setMem, MachState.mk.injEq, true_and, and_true]
  funext k
  by_cases hk : k = a
  · subst hk; simp
  · simp [hk]

/-- **STLF Step Soundness & Cache Invariant Preservation**:
    For every `X64Inst`, if `CacheValid st c` holds before the step, then the rewritten
    instruction `i'` produces the exact same `MachState` as `i`, and `CacheValid` is preserved
    on the post-state. -/
theorem stlf_step_sound (st : MachState) (c : StlfCache) (i : X64Inst) (hv : CacheValid st c) :
    let res := stlfStep c i
    execInst st res.2 = execInst st i ∧ CacheValid (execInst st i) res.1 := by
  cases i with
  | nop => exact ⟨rfl, hv⟩
  | movRR dst src =>
      simp only [stlfStep]
      split
      · rename_i hds
        have heq : dst = src := beq_iff_eq.mp hds
        subst heq
        exact ⟨(setGpr_self st dst).symm, by simpa [execInst, setGpr_self] using hv⟩
      · exact ⟨rfl, cacheValid_setGpr hv dst (st.gpr src)⟩
  | movRI dst imm =>
      exact ⟨rfl, cacheValid_setGpr hv dst imm⟩
  | addRR dst src =>
      exact ⟨rfl, cacheValid_setGpr_flags hv dst (st.gpr dst + st.gpr src) _⟩
  | subRR dst src =>
      exact ⟨rfl, cacheValid_setGpr_flags hv dst (st.gpr dst - st.gpr src) _⟩
  | xorRR dst src =>
      exact ⟨rfl, cacheValid_setGpr_flags hv dst (st.gpr dst ^^^ st.gpr src) _⟩
  | loadMem dst base disp =>
      have hpostCache : CacheValid (setGpr st dst (st.mem (effAddr st base disp)))
          (if dst != base then
             { base := base, disp := disp, valReg := some dst } :: pruneGpr c dst
           else pruneGpr c dst) := by
        split
        · rename_i hdb
          have hne : base ≠ dst := Ne.symm (bne_iff_ne.mp hdb)
          intro e he
          cases he with
          | head =>
              simp only [effAddr_setGpr_ne st hne]
              change st.mem (effAddr st base disp) = (setGpr st dst (st.mem (effAddr st base disp))).gpr dst
              simp [setGpr]
          | tail _ hmem =>
              exact cacheValid_setGpr hv dst (st.mem (effAddr st base disp)) e hmem
        · exact cacheValid_setGpr hv dst (st.mem (effAddr st base disp))
      simp only [stlfStep]
      cases hl : cacheLookup c base disp with
      | none =>
          exact ⟨rfl, hpostCache⟩
      | some val =>
          cases val with
          | none =>
              have hm : st.mem (effAddr st base disp) = 0#64 := cacheLookup_sound hv hl
              exact ⟨by simp [execInst, hm], hpostCache⟩
          | some hit =>
              have hm : st.mem (effAddr st base disp) = st.gpr hit := cacheLookup_sound hv hl
              dsimp only
              split
              · rename_i hhd
                have heq : hit = dst := beq_iff_eq.mp hhd
                subst heq
                exact ⟨by simp [execInst, hm, setGpr_self], by simpa [execInst, hm, setGpr_self] using hv⟩
              · exact ⟨by simp [execInst, hm], hpostCache⟩
  | storeMem base src disp =>
      simp only [stlfStep]
      split
      · rename_i hl
        have hm : st.mem (effAddr st base disp) = st.gpr src :=
          cacheLookup_sound hv (beq_iff_eq.mp hl)
        have hst : execInst st (.storeMem base src disp) = st := by
          simp only [execInst, ← hm, setMem_self]
        exact ⟨hst.symm, by rw [hst]; exact hv⟩
      · refine ⟨rfl, ?_⟩
        intro e he
        simp only [List.mem_singleton] at he
        subst he
        simp [execInst, setMem, effAddr, cacheVal]
  | storeZeroMem base disp =>
      simp only [stlfStep]
      split
      · rename_i hl
        have hm : st.mem (effAddr st base disp) = 0#64 :=
          cacheLookup_sound hv (beq_iff_eq.mp hl)
        have hst : execInst st (.storeZeroMem base disp) = st := by
          simp only [execInst, ← hm, setMem_self]
        exact ⟨hst.symm, by rw [hst]; exact hv⟩
      · refine ⟨rfl, ?_⟩
        intro e he
        simp only [List.mem_singleton] at he
        subst he
        simp [execInst, setMem, effAddr, cacheVal]
  | movsdRR dst src =>
      simp only [stlfStep]
      split
      · rename_i hds
        have heq : dst = src := beq_iff_eq.mp hds
        subst heq
        exact ⟨(setXmm_self st dst).symm, by simpa [execInst, setXmm_self] using hv⟩
      · exact ⟨rfl, cacheValid_setXmm hv dst (st.xmm src)⟩
  | movsdLoad dst base disp =>
      exact ⟨rfl, cacheValid_setXmm hv dst (st.mem (effAddr st base disp))⟩
  | movsdStore base src disp =>
      refine ⟨rfl, ?_⟩
      intro _ he; cases he
  | barrier =>
      refine ⟨rfl, ?_⟩
      intro _ he; cases he

private theorem stlf_stream_sound_aux (c : StlfCache) (s : List X64Inst) :
    ∀ st : MachState, CacheValid st c → execStream st (stlfStream c s) = execStream st s := by
  induction s generalizing c with
  | nil => intro _ _; rfl
  | cons i is ih =>
      intro st hv
      have hstep := stlf_step_sound st c i hv
      simp only [stlfStream, execStream_cons]
      rw [hstep.1]
      exact ih (stlfStep c i).1 (execInst st i) hstep.2

/-- **Concrete Machine STLF Soundness Theorem**:
    Running `stlfStream []` over any `X64Inst` stream preserves exact `MachState` semantics. -/
theorem stlf_stream_sound (s : List X64Inst) : SemEquiv s (stlfStream [] s) := by
  intro st
  exact (stlf_stream_sound_aux [] s st (fun _ h => by cases h)).symm

/-! ## Part 6: End-to-End Composition, `@cryptosafe` Guard, & Branch/Reloc Offset Remapping -/

/-- **End-to-End Pill `MachStream` Single-Decode Soundness Theorem**:
    Instantiating `canonicalCodec`, any `ValidSchedPerm`-respecting scheduler `sched`, and
    concrete `stlfStream []`, the single-decode fused pipeline produces bit-for-bit identical
    output bytes to `encode -> decode -> sched -> encode -> decode -> stlf -> encode` AND
    preserves exact architectural `MachState` semantics on every input stream `s`. -/
theorem end_to_end_pill_machstream_sound
    (sched : List X64Inst → List X64Inst)
    (hsched : ∀ s, ValidSchedPerm s (sched s))
    (s : List X64Inst) (st : MachState) :
    unfusedPipeline canonicalCodec sched (stlfStream []) s =
      some (fusedPipeline canonicalCodec sched (stlfStream []) s) ∧
    execBytes canonicalCodec (fusedPipeline canonicalCodec sched (stlfStream []) s) st =
      some (execStream st s) := by
  refine ⟨pipeline_fusion_exact_bytes canonicalCodec canonicalCodec_round_trip sched
            (stlfStream []) s, ?_⟩
  exact (pipeline_fusion_preserves_machine_state canonicalCodec canonicalCodec_round_trip
    sched (stlfStream []) (fun t => valid_sched_perm_sound (hsched t))
    stlf_stream_sound s st).1

/-- `@cryptosafe` unit wrapper mirroring `x64_machstream_optimize_unit`:
    returns `(bytes, decode_count, encode_count, skipped_cryptosafe)`. -/
def machstreamOptimizeBytes (c : MachCodec) (opt : List X64Inst → List X64Inst)
    (cryptosafe : Bool) (b : ByteBuf) : ByteBuf × Nat × Nat × Nat :=
  if cryptosafe then (b, 0, 0, 1)
  else
    match c.decode b with
    | none => (b, 1, 0, 0)
    | some s => (c.encode (opt s), 1, 1, 0)

/-- **`@cryptosafe` Verbatim Preservation Theorem**:
    When `cryptosafe = true`, `machstreamOptimizeBytes` returns the raw machine-code bytes
    verbatim with `decode_count = 0`, `encode_count = 0`, and `skipped_cryptosafe = 1`. -/
theorem cryptosafe_skips_machstream_verbatim (c : MachCodec)
    (opt : List X64Inst → List X64Inst) (b : ByteBuf) :
    machstreamOptimizeBytes c opt true b = (b, 0, 0, 1) := rfl

/-- **Exact Branch `rel32` & Relocation Offset Remap Arithmetic**:
    Mirrors `x64_machstream_encode` in `x64_v4_pmu_opt_ext.zed`:
    1. Patching `d = no_all[t] - ne[k]` makes `ne[k] + d = no_all[t]` exactly.
    2. Copying a relocation-bearing instruction byte-for-byte preserves its intra-instruction
       relocation offset `ro - offs[fi]` inside `[no_all[fi], no_all[fi] + (ends[fi] - offs[fi]))`. -/
theorem branch_and_reloc_remap_exact (ne_k no_t : Int)
    (offs_fi ends_fi ro no_fi : Nat)
    (hge : offs_fi ≤ ro) (hlt : ro < ends_fi) :
    let d := no_t - ne_k
    let new_ro := no_fi + (ro - offs_fi)
    ne_k + d = no_t ∧ no_fi ≤ new_ro ∧ new_ro < no_fi + (ends_fi - offs_fi) := by
  omega

/-! ## Part 7: Explicit Negative-Control Counterexample Theorems -/

/-- A buggy lossy codec that collapses `xorRR` into `nop` during encoding, violating
    `CodecRoundTrip` (`decode (encode s) = some s`). -/
def lossyEncodeInst : X64Inst → ByteBuf
  | .xorRR _ _ => encodeInst .nop
  | i => encodeInst i

def lossyEncodeStream : List X64Inst → ByteBuf
  | [] => []
  | i :: is => lossyEncodeInst i ++ lossyEncodeStream is

def lossyCodec : MachCodec :=
  { encode := lossyEncodeStream, decode := decodeStream }

/-- **Negative Control 1 (Non-Round-Trip Codec Breaks Fusion & Semantics)**:
    When `decode (encode s) ≠ some s`, the fused pipeline fails to preserve machine-state
    semantics on `s = [xorRR rax rax]` (leaving `rax = 42` instead of `0`),
    AND a pass sensitive to `xorRR` produces different bytes in unfused vs. fused execution! -/
theorem neg_non_roundtrip_codec_breaks_fusion :
    ∃ (sched : List X64Inst → List X64Inst) (s : List X64Inst) (st : MachState),
      lossyCodec.decode (lossyCodec.encode s) ≠ some s ∧
      unfusedPipeline lossyCodec sched id s ≠
        some (fusedPipeline lossyCodec sched id s) ∧
      execBytes lossyCodec (fusedPipeline lossyCodec id id s) st ≠
        some (execStream st s) := by
  let sched : List X64Inst → List X64Inst := fun xs =>
    match xs with
    | .xorRR _ _ :: _ => [.movRI regRax 7#64]
    | _ => xs
  let s : List X64Inst := [.xorRR regRax regRax]
  let st : MachState :=
    { gpr := fun _ => 42#64, xmm := fun _ => 0#64, mem := fun _ => 0#64, flagZ := false }
  refine ⟨sched, s, st, ?_, ?_, ?_⟩
  · decide
  · decide
  · intro h
    have h1 : (execBytes lossyCodec (fusedPipeline lossyCodec id id s) st).map (fun m => m.gpr regRax) =
        some 42#64 := by decide
    have h2 : (some (execStream st s)).map (fun m => m.gpr regRax) = some 0#64 := by decide
    rw [h] at h1
    rw [h1] at h2
    exact absurd h2 (by decide)

/-- **Negative Control 2 (Unsound Scheduler Violating RAW Hazard Breaks Semantics)**:
    Swapping `[movRI rax 42, addRR rbp rax]` violates `Indep` (RAW hazard on `rax`) and changes
    the final `MachState`. -/
theorem neg_unsound_sched_raw_hazard_breaks_semantics :
    let a := X64Inst.movRI regRax 42#64
    let b := X64Inst.addRR regRbp regRax
    ¬ Indep a b ∧ ¬ SemEquiv [a, b] [b, a] := by
  refine ⟨?_, ?_⟩
  · intro hind
    exact hind.noRawGpr regRax (by simp [gprWrites]) (by simp [gprReads])
  · intro heq
    let st : MachState :=
      { gpr := fun _ => 0#64, xmm := fun _ => 0#64, mem := fun _ => 0#64, flagZ := false }
    have h := congrArg (fun m => m.gpr regRbp) (heq st)
    exact absurd h (by decide)

/-- **Negative Control 3 (STLF Missing Register Prune Breaks Semantics)**:
    If STLF forwards a cached register `rax` after `rax` is overwritten (`storeMem rbp rax 8;
    movRI rax 99; loadMem r1 rbp 8`), forwarding `movRR r1 rax` yields `99` instead of `7`. -/
theorem neg_stlf_missing_reg_prune_breaks_semantics :
    ¬ SemEquiv
      [.storeMem regRbp regRax 8#32, .movRI regRax 99#64, .loadMem ⟨1, by decide⟩ regRbp 8#32]
      [.storeMem regRbp regRax 8#32, .movRI regRax 99#64, .movRR ⟨1, by decide⟩ regRax] := by
  intro heq
  let st : MachState :=
    { gpr := fun r => if r == regRax then 7#64 else 0#64,
      xmm := fun _ => 0#64, mem := fun _ => 0#64, flagZ := false }
  have h := congrArg (fun m => m.gpr ⟨1, by decide⟩) (heq st)
  exact absurd h (by decide)

/-- **Negative Control 4 (STLF Missing Memory-Alias Prune Breaks Semantics)**:
    If STLF fails to invalidate cached `(rbp, 8) -> rax` on an intervening store to the same
    slot `(rbp, 8) <- r2`, forwarding `rax` yields stale `7` instead of `55`. -/
theorem neg_stlf_missing_mem_prune_breaks_semantics :
    ¬ SemEquiv
      [.storeMem regRbp regRax 8#32, .storeMem regRbp ⟨2, by decide⟩ 8#32,
       .loadMem ⟨1, by decide⟩ regRbp 8#32]
      [.storeMem regRbp regRax 8#32, .storeMem regRbp ⟨2, by decide⟩ 8#32,
       .movRR ⟨1, by decide⟩ regRax] := by
  intro heq
  let st : MachState :=
    { gpr := fun r => if r == regRax then 7#64 else if r == ⟨2, by decide⟩ then 55#64 else 0#64,
      xmm := fun _ => 0#64, mem := fun _ => 0#64, flagZ := false }
  have h := congrArg (fun m => m.gpr ⟨1, by decide⟩) (heq st)
  exact absurd h (by decide)

/-- **Negative Control 5 (Bypassing `@cryptosafe` Guard Mutates Constant-Time Byte Stream)**:
    Running STLF without the `@cryptosafe` guard rewrites `[storeMem rbp rax 8, loadMem r1 rbp 8]`
    into a different byte sequence, violating verbatim constant-time preservation. -/
theorem neg_cryptosafe_bypass_mutates_bytes :
    let r1 : Reg := ⟨1, by decide⟩
    let s : List X64Inst := [.storeMem regRbp regRax 8#32, .loadMem r1 regRbp 8#32]
    let rawBytes := canonicalCodec.encode s
    (machstreamOptimizeBytes canonicalCodec (stlfStream []) false rawBytes).1 ≠ rawBytes := by
  decide

/-! ## Zero-Trust Kernel Axiom Audits (`#guard_msgs in #print axioms`) -/

/--
info: 'ZedVerify.PillMachStreamSingleDecodeSound.pipeline_fusion_exact_bytes' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.PillMachStreamSingleDecodeSound.pipeline_fusion_exact_bytes

/--
info: 'ZedVerify.PillMachStreamSingleDecodeSound.pipeline_fusion_from_bytes_exact' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.PillMachStreamSingleDecodeSound.pipeline_fusion_from_bytes_exact

/--
info: 'ZedVerify.PillMachStreamSingleDecodeSound.pipeline_fusion_preserves_machine_state' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.PillMachStreamSingleDecodeSound.pipeline_fusion_preserves_machine_state

/--
info: 'ZedVerify.PillMachStreamSingleDecodeSound.pipeline_fusion_general_n_passes' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.PillMachStreamSingleDecodeSound.pipeline_fusion_general_n_passes

/--
info: 'ZedVerify.PillMachStreamSingleDecodeSound.fusion_codec_savings' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.PillMachStreamSingleDecodeSound.fusion_codec_savings

/--
info: 'ZedVerify.PillMachStreamSingleDecodeSound.canonicalCodec_round_trip' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.PillMachStreamSingleDecodeSound.canonicalCodec_round_trip

/--
info: 'ZedVerify.PillMachStreamSingleDecodeSound.indep_swap_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.PillMachStreamSingleDecodeSound.indep_swap_sound

/--
info: 'ZedVerify.PillMachStreamSingleDecodeSound.valid_sched_perm_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.PillMachStreamSingleDecodeSound.valid_sched_perm_sound

/--
info: 'ZedVerify.PillMachStreamSingleDecodeSound.stlf_step_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.PillMachStreamSingleDecodeSound.stlf_step_sound

/--
info: 'ZedVerify.PillMachStreamSingleDecodeSound.stlf_stream_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.PillMachStreamSingleDecodeSound.stlf_stream_sound

/--
info: 'ZedVerify.PillMachStreamSingleDecodeSound.end_to_end_pill_machstream_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.PillMachStreamSingleDecodeSound.end_to_end_pill_machstream_sound

/--
info: 'ZedVerify.PillMachStreamSingleDecodeSound.cryptosafe_skips_machstream_verbatim' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.PillMachStreamSingleDecodeSound.cryptosafe_skips_machstream_verbatim

/--
info: 'ZedVerify.PillMachStreamSingleDecodeSound.branch_and_reloc_remap_exact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.PillMachStreamSingleDecodeSound.branch_and_reloc_remap_exact

/--
info: 'ZedVerify.PillMachStreamSingleDecodeSound.neg_non_roundtrip_codec_breaks_fusion' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.PillMachStreamSingleDecodeSound.neg_non_roundtrip_codec_breaks_fusion

/--
info: 'ZedVerify.PillMachStreamSingleDecodeSound.neg_unsound_sched_raw_hazard_breaks_semantics' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.PillMachStreamSingleDecodeSound.neg_unsound_sched_raw_hazard_breaks_semantics

/--
info: 'ZedVerify.PillMachStreamSingleDecodeSound.neg_stlf_missing_reg_prune_breaks_semantics' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.PillMachStreamSingleDecodeSound.neg_stlf_missing_reg_prune_breaks_semantics

/--
info: 'ZedVerify.PillMachStreamSingleDecodeSound.neg_stlf_missing_mem_prune_breaks_semantics' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.PillMachStreamSingleDecodeSound.neg_stlf_missing_mem_prune_breaks_semantics

/--
info: 'ZedVerify.PillMachStreamSingleDecodeSound.neg_cryptosafe_bypass_mutates_bytes' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.PillMachStreamSingleDecodeSound.neg_cryptosafe_bypass_mutates_bytes

end ZedVerify.PillMachStreamSingleDecodeSound
