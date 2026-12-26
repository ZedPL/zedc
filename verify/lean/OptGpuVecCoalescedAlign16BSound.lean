/-
  Wave 72 — Zero-Trust Lean 4.36.0 Formal Soundness Proof
  Repository: ZedPL/zedc
  Module: verify/lean/OptGpuVecCoalescedAlign16BSound.lean

  GPU Coalesced Vectorized Load/Store Lowering (`>= 16B` Address-Space Alignment, CODEX B12):
  Formalizes GPU coalesced 128-bit vectorized load/store lowering across PTX and SPIR-V
  targets:
    - PTX `ld.global.v2.f64` / `st.global.v2.f64` (2 × 64-bit `f64`, 16B aligned)
    - PTX `ld.global.v4.f32` / `st.global.v4.f32` (4 × 32-bit `f32`, 16B aligned)
    - SPIR-V `OpLoad %v2f64 Aligned 16` / `OpStore %v2f64 Aligned 16` (2 × `f64`, 16B aligned)
    - SPIR-V `OpLoad %v4f32 Aligned 16` / `OpStore %v4f32 Aligned 16` (4 × `f32`, 16B aligned)

  Guarded by CODEX B12 computed address-space alignment (`>= 16B`) and contiguous unit-stride
  lane layout, proving:
    1. Decidable GPU address-expression IR (`AddrExpr`) and CODEX B12 conservative byte-alignment
       analyzer (`analyzeAlign`, `isNonNegExpr`, `hasAlign16B`) with universal soundness
       (`analyzeAlign_sound`, `isNonNegExpr_sound`, `hasAlign16B_sound`).
    2. Concrete byte-addressable GPU memory operational semantics (`GpuMem`, `execVecLoad`,
       `execVecStore`, `execScalarLoadBundle`, `execScalarStoreBundle`) with explicit hardware
       alignment, negativity, and address-space traps.
    3. Fail-closed coalesced lowering pass (`lowerCoalescedAccess`) emitting 16B-aligned vector
       instructions only when `canLowerVec16B` holds, and safe scalar fallback sequences otherwise.
    4. Main safety theorems (`lowerCoalesced_no_misaligned_vec_load`,
       `lowerCoalesced_no_misaligned_vec_store`, `lowerCoalesced_never_traps_misaligned`):
       NO misaligned, negative, or wrong-address-space vector access is ever emitted.
    5. Bit-exact semantic equivalence (`lowerCoalesced_load_equiv`, `lowerCoalesced_store_equiv`)
       between the lowered instruction (vector or scalar fallback) and the scalar bundle.
    6. Warp-level 32-lane coalescing invariant (`warp_coalesced_16b_aligned`,
       `warp_coalesced_disjoint_lanes`): every lane in a 32-thread warp is 16B-aligned with
       pairwise disjoint contiguous 16B byte footprints.
    7. Concrete positive witnesses + 5 negative-control counterexample theorems proving that
       weakening any guard (8B-only `f64` alignment, 4B-only `f32` alignment, non-global address
       space, stride-8 dynamic thread index, or non-contiguous lane offsets) causes hardware
       alignment/space traps or semantic divergence.

  Standalone (zero imports beyond Lean 4 `Init`), zero-trust checked with:
    lean --trust=0 -DwarningAsError=true verify/lean/OptGpuVecCoalescedAlign16BSound.lean
    bash scripts/check_lean_proofs.sh verify/lean/OptGpuVecCoalescedAlign16BSound.lean
-/

namespace ZedVerify.OptGpuVecCoalescedAlign16BSound

/-! ## Section 1: GPU Targets, Address Spaces, Vector Shapes & Hardware Widths -/

/-- GPU compilation backend target for coalesced vector lowering. -/
inductive GpuTarget where
  | ptx
  | spirv
  deriving DecidableEq, Repr

/-- GPU address spaces. Global vectorized loads/stores (`ld.global.v2.f64`,
    `ld.global.v4.f32`, SPIR-V `StorageBuffer` `v2f64`/`v4f32`) require `.global`. -/
inductive AddrSpace where
  | global
  | shared
  | localMem
  | constant
  deriving DecidableEq, Repr

/-- Supported 128-bit (16-byte) coalesced vector shapes. -/
inductive VecShape where
  | v2f64  -- 2 lanes × 8 bytes = 16 bytes (`ld.global.v2.f64` / SPIR-V `v2f64`)
  | v4f32  -- 4 lanes × 4 bytes = 16 bytes (`ld.global.v4.f32` / SPIR-V `v4f32`)
  deriving DecidableEq, Repr

/-- Direction of memory access. -/
inductive AccessKind where
  | load
  | store
  deriving DecidableEq, Repr

/-- Number of scalar lanes packed into a 128-bit coalesced vector access. -/
def VecShape.laneCount : VecShape → Nat
  | .v2f64 => 2
  | .v4f32 => 4

/-- Byte width (and natural scalar alignment) of each lane in `s`. -/
def VecShape.elemBytes : VecShape → Nat
  | .v2f64 => 8
  | .v4f32 => 4

/-- Total byte width and mandatory hardware alignment (16B) of the coalesced vector access. -/
def VecShape.vecBytes : VecShape → Nat
  | .v2f64 => 16
  | .v4f32 => 16

theorem VecShape.lane_mul_elem_eq_vec (s : VecShape) :
    s.laneCount * s.elemBytes = s.vecBytes := by
  cases s <;> decide

theorem VecShape.vecBytes_eq_16 (s : VecShape) : s.vecBytes = 16 := by
  cases s <;> decide

theorem VecShape.elemBytes_dvd_16 (s : VecShape) : s.elemBytes ∣ 16 := by
  cases s <;> decide

theorem VecShape.elemBytes_pos (s : VecShape) : 0 < s.elemBytes := by
  cases s <;> decide

/-! ## Section 2: CODEX B12 Computed Address Expression IR & Runtime Environment -/

/-- Runtime GPU thread/kernel environment mapping buffer IDs to base addresses,
    thread/loop parameters (e.g., `tid.x`, `blockIdx.x`, induction vars) to integer
    values, branch selectors to booleans, and opaque runtime values. -/
structure GpuEnv where
  bufBase   : Nat → Int
  paramVal  : Nat → Int
  condVal   : Nat → Bool
  opaqueVal : Nat → Int

/-- Static buffer provenance table recording each buffer's declared address space,
    guaranteed base byte alignment (positive), and non-negativity contract. -/
structure BufInfo where
  space     : AddrSpace
  baseAlign : Nat
  deriving DecidableEq, Repr

/-- Environment validity contract: every buffer base in `env` is non-negative and
    divisible by its statically declared `baseAlign`, and non-negative parameters
    (`tid.x`, `blockIdx.x`, loop induction indices) are `≥ 0`. -/
def EnvValid (bufs : Nat → BufInfo) (env : GpuEnv) : Prop :=
  (∀ b, 0 < (bufs b).baseAlign) ∧
  (∀ b, 0 ≤ env.bufBase b ∧ ((bufs b).baseAlign : Int) ∣ env.bufBase b) ∧
  (∀ p, 0 ≤ env.paramVal p)

/-- Computed GPU byte-address expression IR (CODEX B12). -/
inductive AddrExpr where
  | bufBase (bufId : Nat)
  | const (imm : Int)
  | param (paramId : Nat)
  | add (lhs rhs : AddrExpr)
  | sub (lhs rhs : AddrExpr)
  | mulConst (e : AddrExpr) (factor : Int)
  | shlConst (e : AddrExpr) (shift : Nat)
  | alignDown16 (e : AddrExpr)
  | select (condId : Nat) (tBranch fBranch : AddrExpr)
  | opaqueVal (id : Nat)
  deriving DecidableEq, Repr

/-- Exact runtime evaluation of a computed GPU byte-address expression. -/
def evalAddrExpr (env : GpuEnv) : AddrExpr → Int
  | .bufBase b       => env.bufBase b
  | .const imm       => imm
  | .param p         => env.paramVal p
  | .add l r         => evalAddrExpr env l + evalAddrExpr env r
  | .sub l r         => evalAddrExpr env l - evalAddrExpr env r
  | .mulConst e k    => evalAddrExpr env e * k
  | .shlConst e s    => evalAddrExpr env e * ((2 ^ s : Nat) : Int)
  | .alignDown16 e   => (evalAddrExpr env e / 16) * 16
  | .select c t f    => if env.condVal c then evalAddrExpr env t else evalAddrExpr env f
  | .opaqueVal id    => env.opaqueVal id

/-! ## Section 3: Decidable CODEX B12 Alignment & Non-Negativity Analyzer -/

/-- Exact positive alignment divisor of a constant integer `k`:
    for `k = 0`, any alignment divides `0` (we report `16`, the vector target alignment);
    for `k ≠ 0`, `k.natAbs` divides `k`. -/
def constAlign (k : Int) : Nat :=
  if k == 0 then 16 else k.natAbs

theorem constAlign_pos (k : Int) : 0 < constAlign k := by
  unfold constAlign
  by_cases h : k = 0
  · simp [h]
  · simp [h]

theorem constAlign_dvd (k : Int) : (constAlign k : Int) ∣ k := by
  unfold constAlign
  by_cases h : k = 0
  · simp [h]
  · simp [h]
    exact Int.natAbs_dvd.mpr (Int.dvd_refl k)

/-- Conservative CODEX B12 byte-alignment analyzer for `AddrExpr`.
    Returns a positive `Nat` divisor `d` guaranteed to divide `evalAddrExpr env e`
    for every valid environment `env`. -/
def analyzeAlign (bufs : Nat → BufInfo) : AddrExpr → Nat
  | .bufBase b     => max 1 (bufs b).baseAlign
  | .const imm     => constAlign imm
  | .param _       => 1
  | .add l r       => Nat.gcd (analyzeAlign bufs l) (analyzeAlign bufs r)
  | .sub l r       => Nat.gcd (analyzeAlign bufs l) (analyzeAlign bufs r)
  | .mulConst e k  =>
      if k == 0 then 16 else analyzeAlign bufs e * k.natAbs
  | .shlConst e s  => analyzeAlign bufs e * (2 ^ s)
  | .alignDown16 _ => 16
  | .select _ t f  => Nat.gcd (analyzeAlign bufs t) (analyzeAlign bufs f)
  | .opaqueVal _   => 1

/-- Decidable non-negativity analyzer for `AddrExpr`. -/
def isNonNegExpr : AddrExpr → Bool
  | .bufBase _     => true
  | .const imm     => decide (0 ≤ imm)
  | .param _       => true
  | .add l r       => isNonNegExpr l && isNonNegExpr r
  | .sub _ _       => false
  | .mulConst e k  => isNonNegExpr e && decide (0 ≤ k)
  | .shlConst e _  => isNonNegExpr e
  | .alignDown16 e => isNonNegExpr e
  | .select _ t f  => isNonNegExpr t && isNonNegExpr f
  | .opaqueVal _   => false

/-- Decidable CODEX B12 `>= 16B` alignment predicate: the statically computed
    alignment divisor is at least 16 and divisible by 16 (ensuring `16 ∣ addr`). -/
def hasAlign16B (bufs : Nat → BufInfo) (e : AddrExpr) : Bool :=
  let a := analyzeAlign bufs e
  decide (16 ≤ a) && (a % 16 == 0)

/-! ### Helper Divisibility Lemmas -/

private theorem nat_gcd_pos_of_pos {a b : Nat} (ha : 0 < a) : 0 < Nat.gcd a b := by
  have hne : Nat.gcd a b ≠ 0 := by
    intro h0
    have ha0 : a = 0 := (Nat.gcd_eq_zero_iff.mp h0).1
    omega
  omega

private theorem int_gcd_dvd_left (a b : Nat) : ((Nat.gcd a b : Nat) : Int) ∣ (a : Int) := by
  exact Int.ofNat_dvd.mpr (Nat.gcd_dvd_left a b)

private theorem int_gcd_dvd_right (a b : Nat) : ((Nat.gcd a b : Nat) : Int) ∣ (b : Int) := by
  exact Int.ofNat_dvd.mpr (Nat.gcd_dvd_right a b)

/-- `analyzeAlign` always produces a strictly positive alignment divisor. -/
theorem analyzeAlign_pos (bufs : Nat → BufInfo) (e : AddrExpr) :
    0 < analyzeAlign bufs e := by
  induction e with
  | bufBase b =>
      simp only [analyzeAlign]
      exact Nat.le_max_left 1 (bufs b).baseAlign
  | const imm =>
      exact constAlign_pos imm
  | param _ =>
      simp [analyzeAlign]
  | add l r ihl _ =>
      simp only [analyzeAlign]
      exact nat_gcd_pos_of_pos ihl
  | sub l r ihl _ =>
      simp only [analyzeAlign]
      exact nat_gcd_pos_of_pos ihl
  | mulConst e k ihe =>
      simp only [analyzeAlign]
      by_cases hk : k = 0
      · simp [hk]
      · simp only [beq_iff_eq, hk, ↓reduceIte]
        exact Nat.mul_pos ihe (Int.natAbs_pos.mpr hk)
  | shlConst e s ihe =>
      simp only [analyzeAlign]
      exact Nat.mul_pos ihe (Nat.pow_pos (by decide : 0 < 2))
  | alignDown16 _ =>
      simp [analyzeAlign]
  | select _ t f iht _ =>
      simp only [analyzeAlign]
      exact nat_gcd_pos_of_pos iht
  | opaqueVal _ =>
      simp [analyzeAlign]

/-- Core CODEX B12 soundness theorem: for any valid GPU environment, the statically
    computed alignment divisor `analyzeAlign bufs e` divides `evalAddrExpr env e`. -/
theorem analyzeAlign_sound
    (bufs : Nat → BufInfo) (env : GpuEnv) (hValid : EnvValid bufs env) (e : AddrExpr) :
    ((analyzeAlign bufs e : Nat) : Int) ∣ evalAddrExpr env e := by
  induction e with
  | bufBase b =>
      simp only [analyzeAlign, evalAddrExpr]
      have hpos : 0 < (bufs b).baseAlign := hValid.1 b
      have hmax : max 1 (bufs b).baseAlign = (bufs b).baseAlign := by omega
      rw [hmax]
      exact (hValid.2.1 b).2
  | const imm =>
      simp only [analyzeAlign, evalAddrExpr]
      exact constAlign_dvd imm
  | param p =>
      simp [analyzeAlign, evalAddrExpr]
  | add l r ihl ihr =>
      simp only [analyzeAlign, evalAddrExpr]
      have hl : ((Nat.gcd (analyzeAlign bufs l) (analyzeAlign bufs r) : Nat) : Int) ∣
          evalAddrExpr env l :=
        Int.dvd_trans (int_gcd_dvd_left _ _) ihl
      have hr : ((Nat.gcd (analyzeAlign bufs l) (analyzeAlign bufs r) : Nat) : Int) ∣
          evalAddrExpr env r :=
        Int.dvd_trans (int_gcd_dvd_right _ _) ihr
      exact Int.dvd_add hl hr
  | sub l r ihl ihr =>
      simp only [analyzeAlign, evalAddrExpr]
      have hl : ((Nat.gcd (analyzeAlign bufs l) (analyzeAlign bufs r) : Nat) : Int) ∣
          evalAddrExpr env l :=
        Int.dvd_trans (int_gcd_dvd_left _ _) ihl
      have hr : ((Nat.gcd (analyzeAlign bufs l) (analyzeAlign bufs r) : Nat) : Int) ∣
          evalAddrExpr env r :=
        Int.dvd_trans (int_gcd_dvd_right _ _) ihr
      exact Int.dvd_sub hl hr
  | mulConst e k ihe =>
      simp only [analyzeAlign, evalAddrExpr]
      by_cases hk : k = 0
      · simp [hk]
      · simp only [beq_iff_eq, hk, ↓reduceIte, Int.natCast_mul]
        have hkd : (k.natAbs : Int) ∣ k := Int.natAbs_dvd.mpr (Int.dvd_refl k)
        exact Int.mul_dvd_mul ihe hkd
  | shlConst e s ihe =>
      simp only [analyzeAlign, evalAddrExpr, Int.natCast_mul]
      exact Int.mul_dvd_mul ihe (Int.dvd_refl _)
  | alignDown16 e =>
      simp only [analyzeAlign, evalAddrExpr]
      exact ⟨evalAddrExpr env e / 16, Int.mul_comm _ _⟩
  | select c t f iht ihf =>
      simp only [analyzeAlign, evalAddrExpr]
      cases env.condVal c
      · simp only [Bool.false_eq_true, ↓reduceIte]
        exact Int.dvd_trans (int_gcd_dvd_right _ _) ihf
      · simp only [↓reduceIte]
        exact Int.dvd_trans (int_gcd_dvd_left _ _) iht
  | opaqueVal _ =>
      simp [analyzeAlign, evalAddrExpr]

/-- Soundness of `isNonNegExpr`: when `true`, the runtime byte address is `≥ 0`. -/
theorem isNonNegExpr_sound
    (bufs : Nat → BufInfo) (env : GpuEnv) (hValid : EnvValid bufs env)
    (e : AddrExpr) (hnn : isNonNegExpr e = true) :
    0 ≤ evalAddrExpr env e := by
  induction e with
  | bufBase b =>
      exact (hValid.2.1 b).1
  | const imm =>
      simp only [isNonNegExpr, decide_eq_true_eq] at hnn
      exact hnn
  | param p =>
      exact hValid.2.2 p
  | add l r ihl ihr =>
      simp only [isNonNegExpr, Bool.and_eq_true] at hnn
      simp only [evalAddrExpr]
      have hl := ihl hnn.1
      have hr := ihr hnn.2
      omega
  | sub _ _ =>
      simp [isNonNegExpr] at hnn
  | mulConst e k ihe =>
      simp only [isNonNegExpr, Bool.and_eq_true, decide_eq_true_eq] at hnn
      simp only [evalAddrExpr]
      exact Int.mul_nonneg (ihe hnn.1) hnn.2
  | shlConst e s ihe =>
      simp only [isNonNegExpr] at hnn
      simp only [evalAddrExpr]
      exact Int.mul_nonneg (ihe hnn) (Int.natCast_nonneg _)
  | alignDown16 e ihe =>
      simp only [isNonNegExpr] at hnn
      simp only [evalAddrExpr]
      have he := ihe hnn
      have hdiv : 0 ≤ evalAddrExpr env e / 16 := Int.ediv_nonneg he (by omega)
      omega
  | select c t f iht ihf =>
      simp only [isNonNegExpr, Bool.and_eq_true] at hnn
      simp only [evalAddrExpr]
      cases env.condVal c
      · exact ihf hnn.2
      · exact iht hnn.1
  | opaqueVal _ =>
      simp [isNonNegExpr] at hnn

/-- Soundness of the CODEX B12 `>= 16B` alignment guard: `hasAlign16B` guarantees
    that `16` divides the concrete runtime byte address. -/
theorem hasAlign16B_sound
    (bufs : Nat → BufInfo) (env : GpuEnv) (hValid : EnvValid bufs env)
    (e : AddrExpr) (h16 : hasAlign16B bufs e = true) :
    (16 : Int) ∣ evalAddrExpr env e := by
  simp only [hasAlign16B, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h16
  have h16dvdNat : 16 ∣ analyzeAlign bufs e := Nat.dvd_of_mod_eq_zero h16.2
  have h16dvdInt : (16 : Int) ∣ ((analyzeAlign bufs e : Nat) : Int) :=
    Int.ofNat_dvd.mpr h16dvdNat
  exact Int.dvd_trans h16dvdInt (analyzeAlign_sound bufs env hValid e)

/-- Non-negative `16`-divisible integer addresses have `addr.toNat % 16 = 0`. -/
theorem toNat_mod_16_eq_zero {addr : Int} (hnn : 0 ≤ addr) (hdvd : (16 : Int) ∣ addr) :
    addr.toNat % 16 = 0 := by
  have hcast : ((addr.toNat : Nat) : Int) = addr := Int.toNat_of_nonneg hnn
  rw [← hcast] at hdvd
  have hnat : 16 ∣ addr.toNat := Int.ofNat_dvd.mp hdvd
  exact Nat.mod_eq_zero_of_dvd hnat

/-! ## Section 4: Concrete Byte-Addressable GPU Memory & Operational Semantics -/

/-- Flat byte-addressable GPU memory (`byteAddr → UInt8`). -/
abbrev GpuMem := Nat → UInt8

/-- Single-byte write into `GpuMem`. -/
def writeByte (m : GpuMem) (addr : Nat) (b : UInt8) : GpuMem :=
  fun a => if a = addr then b else m a

/-- Read `n` contiguous bytes starting at `addr`. -/
def readBytes (m : GpuMem) (addr : Nat) : Nat → List UInt8
  | 0     => []
  | n + 1 => m addr :: readBytes m (addr + 1) n

/-- Write a list of bytes contiguously starting at `addr`. -/
def writeBytes (m : GpuMem) (addr : Nat) : List UInt8 → GpuMem
  | []      => m
  | b :: bs => writeBytes (writeByte m addr b) (addr + 1) bs

theorem readBytes_add (m : GpuMem) (addr a b : Nat) :
    readBytes m addr (a + b) = readBytes m addr a ++ readBytes m (addr + a) b := by
  induction a generalizing addr with
  | zero =>
      simp [readBytes]
  | succ k ih =>
      have h1 : k + 1 + b = (k + b) + 1 := by omega
      rw [h1]
      simp only [readBytes, List.cons_append]
      rw [ih (addr + 1)]
      have h2 : addr + 1 + k = addr + (k + 1) := by omega
      rw [h2]

theorem writeBytes_append (m : GpuMem) (addr : Nat) (xs ys : List UInt8) :
    writeBytes m addr (xs ++ ys) = writeBytes (writeBytes m addr xs) (addr + xs.length) ys := by
  induction xs generalizing m addr with
  | nil =>
      simp [writeBytes]
  | cons b bs ih =>
      simp only [List.cons_append, writeBytes, List.length_cons]
      rw [ih (writeByte m addr b) (addr + 1)]
      have h : addr + 1 + bs.length = addr + (bs.length + 1) := by omega
      rw [h]

/-- A 16-byte vector payload represented as 16 bytes (2 × 8B for `v2.f64`, 4 × 4B for `v4.f32`). -/
abbrev Vec16Bytes := List UInt8

/-- Concrete PTX / SPIR-V coalesced 128-bit vector instructions modeled in this proof. -/
inductive GpuVecInstr where
  | ptxLdGlobalV2F64   -- `ld.global.v2.f64 {%fd0, %fd1}, [%rd0];`
  | ptxStGlobalV2F64   -- `st.global.v2.f64 [%rd0], {%fd0, %fd1};`
  | ptxLdGlobalV4F32   -- `ld.global.v4.f32 {%f0, %f1, %f2, %f3}, [%rd0];`
  | ptxStGlobalV4F32   -- `st.global.v4.f32 [%rd0], {%f0, %f1, %f2, %f3};`
  | spirvLoadV2F64     -- `OpLoad %v2f64 %ptr Aligned 16`
  | spirvStoreV2F64    -- `OpStore %ptr %val Aligned 16` (`%v2f64`)
  | spirvLoadV4F32     -- `OpLoad %v4f32 %ptr Aligned 16`
  | spirvStoreV4F32    -- `OpStore %ptr %val Aligned 16` (`%v4f32`)
  deriving DecidableEq, Repr

/-- Vector shape associated with a concrete GPU vector instruction. -/
def GpuVecInstr.shape : GpuVecInstr → VecShape
  | .ptxLdGlobalV2F64 | .ptxStGlobalV2F64 | .spirvLoadV2F64 | .spirvStoreV2F64 => .v2f64
  | .ptxLdGlobalV4F32 | .ptxStGlobalV4F32 | .spirvLoadV4F32 | .spirvStoreV4F32 => .v4f32

/-- Access direction associated with a concrete GPU vector instruction. -/
def GpuVecInstr.kind : GpuVecInstr → AccessKind
  | .ptxLdGlobalV2F64 | .ptxLdGlobalV4F32 | .spirvLoadV2F64 | .spirvLoadV4F32 => .load
  | .ptxStGlobalV2F64 | .ptxStGlobalV4F32 | .spirvStoreV2F64 | .spirvStoreV4F32 => .store

/-- Lowered GPU memory access: either a single 16B coalesced vector instruction
    or a fail-closed scalar fallback sequence of `shape.laneCount` scalar accesses. -/
inductive LoweredAccess where
  | vec16 (instr : GpuVecInstr) (space : AddrSpace) (baseExpr : AddrExpr)
  | scalarFallback (target : GpuTarget) (space : AddrSpace) (shape : VecShape)
                   (kind : AccessKind) (baseExpr : AddrExpr) (laneOffsets : List Int)
  deriving DecidableEq, Repr

/-- Hardware execution result for a GPU load operation. -/
inductive LoadResult where
  | ok (bytes : List UInt8)
  | trapNegative (rawAddr : Int)
  | trapMisaligned (byteAddr : Nat) (reqAlign : Nat)
  | trapWrongAddrSpace (actual : AddrSpace)
  deriving DecidableEq, Repr

/-- Hardware execution result for a GPU store operation. -/
inductive StoreResult where
  | ok (mem : GpuMem)
  | trapNegative (rawAddr : Int)
  | trapMisaligned (byteAddr : Nat) (reqAlign : Nat)
  | trapWrongAddrSpace (actual : AddrSpace)

/-- Predicate checking that a `LoadResult` did not trap. -/
def LoadResult.isOk : LoadResult → Bool
  | .ok _ => true
  | _     => false

/-- Predicate checking that a `StoreResult` did not trap. -/
def StoreResult.isOk : StoreResult → Bool
  | .ok _ => true
  | _     => false

/-- Execute a single 128-bit coalesced vector load with hardware checks:
    1. Address space MUST be `.global`.
    2. Effective address MUST be non-negative.
    3. Effective address MUST be 16-byte aligned (`uaddr % 16 == 0`). -/
def execVecLoad
    (space : AddrSpace) (rawAddr : Int) (m : GpuMem) : LoadResult :=
  if space != .global then
    .trapWrongAddrSpace space
  else if rawAddr < 0 then
    .trapNegative rawAddr
  else
    let uaddr := rawAddr.toNat
    if uaddr % 16 == 0 then
      .ok (readBytes m uaddr 16)
    else
      .trapMisaligned uaddr 16

/-- Execute a single 128-bit coalesced vector store with hardware checks:
    1. Address space MUST be `.global`.
    2. Effective address MUST be non-negative.
    3. Effective address MUST be 16-byte aligned (`uaddr % 16 == 0`). -/
def execVecStore
    (space : AddrSpace) (rawAddr : Int) (payload : List UInt8) (m : GpuMem) : StoreResult :=
  if space != .global then
    .trapWrongAddrSpace space
  else if rawAddr < 0 then
    .trapNegative rawAddr
  else
    let uaddr := rawAddr.toNat
    if uaddr % 16 == 0 then
      .ok (writeBytes m uaddr payload)
    else
      .trapMisaligned uaddr 16

/-- Execute a scalar bundle of loads at `baseAddr + off` for each offset in `laneOffsets`,
    enforcing natural scalar element alignment (`shape.elemBytes`). -/
def execScalarLoadBundle
    (shape : VecShape) (baseAddr : Int) (laneOffsets : List Int) (m : GpuMem) : LoadResult :=
  match laneOffsets with
  | [] => .ok []
  | off :: rest =>
      let addr := baseAddr + off
      if addr < 0 then
        .trapNegative addr
      else
        let uaddr := addr.toNat
        let req := shape.elemBytes
        if uaddr % req == 0 then
          match execScalarLoadBundle shape baseAddr rest m with
          | .ok bs => .ok (readBytes m uaddr req ++ bs)
          | err    => err
        else
          .trapMisaligned uaddr req

/-- Execute a scalar bundle of stores at `baseAddr + off` for each offset in `laneOffsets`,
    consuming `shape.elemBytes` bytes from `payload` per lane and enforcing natural scalar
    element alignment (`shape.elemBytes`). -/
def execScalarStoreBundle
    (shape : VecShape) (baseAddr : Int) (laneOffsets : List Int)
    (payload : List UInt8) (m : GpuMem) : StoreResult :=
  match laneOffsets with
  | [] => .ok m
  | off :: rest =>
      let addr := baseAddr + off
      if addr < 0 then
        .trapNegative addr
      else
        let uaddr := addr.toNat
        let req := shape.elemBytes
        if uaddr % req == 0 then
          let laneBytes := payload.take req
          let remBytes := payload.drop req
          let m' := writeBytes m uaddr laneBytes
          execScalarStoreBundle shape baseAddr rest remBytes m'
        else
          .trapMisaligned uaddr req

/-- Execute a lowered load access (`vec16` or `scalarFallback`). -/
def execLoweredLoad (env : GpuEnv) (m : GpuMem) : LoweredAccess → LoadResult
  | .vec16 _ space baseExpr =>
      execVecLoad space (evalAddrExpr env baseExpr) m
  | .scalarFallback _ _ shape _ baseExpr offs =>
      execScalarLoadBundle shape (evalAddrExpr env baseExpr) offs m

/-- Execute a lowered store access (`vec16` or `scalarFallback`). -/
def execLoweredStore (env : GpuEnv) (payload : List UInt8) (m : GpuMem) :
    LoweredAccess → StoreResult
  | .vec16 _ space baseExpr =>
      execVecStore space (evalAddrExpr env baseExpr) payload m
  | .scalarFallback _ _ shape _ baseExpr offs =>
      execScalarStoreBundle shape (evalAddrExpr env baseExpr) offs payload m

/-! ## Section 5: Fail-Closed Coalesced 16B Vector Lowering Pass -/

/-- Canonical contiguous lane byte offsets for each 128-bit vector shape:
    - `v2f64`: `[0, 8]`
    - `v4f32`: `[0, 4, 8, 12]` -/
def canonicalLaneOffsets : VecShape → List Int
  | .v2f64 => [0, 8]
  | .v4f32 => [0, 4, 8, 12]

/-- Select the concrete target vector instruction (`ld.global.v2.f64`, `ld.global.v4.f32`,
    SPIR-V `v2f64`, etc.). -/
def selectVecInstr : GpuTarget → VecShape → AccessKind → GpuVecInstr
  | .ptx,   .v2f64, .load  => .ptxLdGlobalV2F64
  | .ptx,   .v2f64, .store => .ptxStGlobalV2F64
  | .ptx,   .v4f32, .load  => .ptxLdGlobalV4F32
  | .ptx,   .v4f32, .store => .ptxStGlobalV4F32
  | .spirv, .v2f64, .load  => .spirvLoadV2F64
  | .spirv, .v2f64, .store => .spirvStoreV2F64
  | .spirv, .v4f32, .load  => .spirvLoadV4F32
  | .spirv, .v4f32, .store => .spirvStoreV4F32

/-- Request bundle representing a candidate coalesced memory access in the GPU optimizer. -/
structure CoalesceCandidate where
  target      : GpuTarget
  space       : AddrSpace
  shape       : VecShape
  kind        : AccessKind
  baseExpr    : AddrExpr
  laneOffsets : List Int
  deriving DecidableEq, Repr

/-- Decidable CODEX B12 safety guard for 16B coalesced vector lowering.
    Returns `true` iff ALL four safety conditions hold:
      1. Address space is `.global`.
      2. Computed address expression is provably non-negative (`isNonNegExpr`).
      3. Computed CODEX B12 alignment is `>= 16B` and divisible by 16 (`hasAlign16B`).
      4. Lane byte offsets are exactly the contiguous canonical offsets (`[0, 8]` or `[0, 4, 8, 12]`). -/
def canLowerVec16B (bufs : Nat → BufInfo) (cand : CoalesceCandidate) : Bool :=
  (cand.space == .global) &&
  isNonNegExpr cand.baseExpr &&
  hasAlign16B bufs cand.baseExpr &&
  (cand.laneOffsets == canonicalLaneOffsets cand.shape)

/-- Fail-closed coalesced vectorization lowering pass.
    Emits a single 128-bit vector load/store iff `canLowerVec16B` holds; otherwise
    falls back to the exact scalar bundle. -/
def lowerCoalescedAccess (bufs : Nat → BufInfo) (cand : CoalesceCandidate) : LoweredAccess :=
  if canLowerVec16B bufs cand then
    .vec16 (selectVecInstr cand.target cand.shape cand.kind) cand.space cand.baseExpr
  else
    .scalarFallback cand.target cand.space cand.shape cand.kind cand.baseExpr cand.laneOffsets

/-! ## Section 6: Soundness Theorems — No Misaligned Vector Access Ever Emitted -/

/-- Whenever `canLowerVec16B` accepts a candidate, the runtime effective byte address
    is non-negative and evenly divisible by 16 (`uaddr % 16 = 0`), and the address space
    is `.global`. -/
theorem canLowerVec16B_guarantees_16B_align
    (bufs : Nat → BufInfo) (env : GpuEnv) (hValid : EnvValid bufs env)
    (cand : CoalesceCandidate) (hOk : canLowerVec16B bufs cand = true) :
    cand.space = .global ∧
    0 ≤ evalAddrExpr env cand.baseExpr ∧
    (evalAddrExpr env cand.baseExpr).toNat % 16 = 0 ∧
    cand.laneOffsets = canonicalLaneOffsets cand.shape := by
  simp only [canLowerVec16B, Bool.and_eq_true, beq_iff_eq] at hOk
  rcases hOk with ⟨⟨⟨hSpace, hNN⟩, h16⟩, hOffs⟩
  have hNonNeg : 0 ≤ evalAddrExpr env cand.baseExpr :=
    isNonNegExpr_sound bufs env hValid cand.baseExpr hNN
  have hDvd16 : (16 : Int) ∣ evalAddrExpr env cand.baseExpr :=
    hasAlign16B_sound bufs env hValid cand.baseExpr h16
  exact ⟨hSpace, hNonNeg, toNat_mod_16_eq_zero hNonNeg hDvd16, hOffs⟩

/-- Main Safety Theorem (Loads): If `lowerCoalescedAccess` emits ANY vector instruction
    (`ld.global.v2.f64`, `ld.global.v4.f32`, SPIR-V `v2f64`, or SPIR-V `v4f32`), executing
    it on ANY valid `GpuEnv` and `GpuMem` NEVER traps (zero misaligned, negative, or
    wrong-address-space accesses). -/
theorem lowerCoalesced_no_misaligned_vec_load
    (bufs : Nat → BufInfo) (env : GpuEnv) (hValid : EnvValid bufs env)
    (cand : CoalesceCandidate) (m : GpuMem)
    (instr : GpuVecInstr) (sp : AddrSpace) (expr : AddrExpr)
    (hEmit : lowerCoalescedAccess bufs cand = .vec16 instr sp expr) :
    execVecLoad sp (evalAddrExpr env expr) m =
      .ok (readBytes m (evalAddrExpr env expr).toNat 16) := by
  unfold lowerCoalescedAccess at hEmit
  split at hEmit
  · rename_i hGuard
    injection hEmit with _ hSp hExpr
    subst hSp
    subst hExpr
    rcases canLowerVec16B_guarantees_16B_align bufs env hValid cand hGuard with
      ⟨hSpace, hNN, hMod16, _⟩
    unfold execVecLoad
    have hNotNeg : ¬ (evalAddrExpr env cand.baseExpr < 0) := by omega
    simp [hSpace, hNotNeg, hMod16]
  · cases hEmit

/-- Main Safety Theorem (Stores): If `lowerCoalescedAccess` emits ANY vector store
    instruction (`st.global.v2.f64`, `st.global.v4.f32`, SPIR-V `v2f64`/`v4f32`), executing
    it on ANY valid `GpuEnv`, `payload`, and `GpuMem` NEVER traps. -/
theorem lowerCoalesced_no_misaligned_vec_store
    (bufs : Nat → BufInfo) (env : GpuEnv) (hValid : EnvValid bufs env)
    (cand : CoalesceCandidate) (payload : List UInt8) (m : GpuMem)
    (instr : GpuVecInstr) (sp : AddrSpace) (expr : AddrExpr)
    (hEmit : lowerCoalescedAccess bufs cand = .vec16 instr sp expr) :
    execVecStore sp (evalAddrExpr env expr) payload m =
      .ok (writeBytes m (evalAddrExpr env expr).toNat payload) := by
  unfold lowerCoalescedAccess at hEmit
  split at hEmit
  · rename_i hGuard
    injection hEmit with _ hSp hExpr
    subst hSp
    subst hExpr
    rcases canLowerVec16B_guarantees_16B_align bufs env hValid cand hGuard with
      ⟨hSpace, hNN, hMod16, _⟩
    unfold execVecStore
    have hNotNeg : ¬ (evalAddrExpr env cand.baseExpr < 0) := by omega
    simp [hSpace, hNotNeg, hMod16]
  · cases hEmit

/-- Corollary: No emitted vector instruction ever produces `.trapMisaligned`. -/
theorem lowerCoalesced_never_traps_misaligned
    (bufs : Nat → BufInfo) (env : GpuEnv) (hValid : EnvValid bufs env)
    (cand : CoalesceCandidate) (m : GpuMem) (payload : List UInt8)
    (instr : GpuVecInstr) (sp : AddrSpace) (expr : AddrExpr)
    (hEmit : lowerCoalescedAccess bufs cand = .vec16 instr sp expr) :
    (∀ a r, execVecLoad sp (evalAddrExpr env expr) m ≠ .trapMisaligned a r) ∧
    (∀ a r, execVecStore sp (evalAddrExpr env expr) payload m ≠ .trapMisaligned a r) := by
  have hL := lowerCoalesced_no_misaligned_vec_load bufs env hValid cand m instr sp expr hEmit
  have hS := lowerCoalesced_no_misaligned_vec_store bufs env hValid cand payload m instr sp expr hEmit
  constructor
  · intro a r hEq
    rw [hL] at hEq
    cases hEq
  · intro a r hEq
    rw [hS] at hEq
    cases hEq

/-! ## Section 7: Bit-Exact Semantic Equivalence (Vector vs. Scalar Bundle) -/

/-- Helper: For any non-negative 16B-aligned base address, executing the canonical
    scalar load bundle (`[0, 8]` for `v2f64`, `[0, 4, 8, 12]` for `v4f32`) reads
    the exact same 16 contiguous bytes as a single 16B vector load. -/
theorem scalarLoadBundle_eq_readBytes16
    (shape : VecShape) (baseAddr : Int) (m : GpuMem)
    (hnn : 0 ≤ baseAddr) (hmod : baseAddr.toNat % 16 = 0) :
    execScalarLoadBundle shape baseAddr (canonicalLaneOffsets shape) m =
      .ok (readBytes m baseAddr.toNat 16) := by
  cases shape with
  | v2f64 =>
      simp only [canonicalLaneOffsets, execScalarLoadBundle, VecShape.elemBytes]
      have h0nn : ¬ (baseAddr + 0 < 0) := by omega
      have h8nn : ¬ (baseAddr + 8 < 0) := by omega
      have h0to : (baseAddr + 0).toNat = baseAddr.toNat := by omega
      have h8to : (baseAddr + 8).toNat = baseAddr.toNat + 8 := by omega
      have h0mod : baseAddr.toNat % 8 = 0 := by omega
      have h8mod : (baseAddr.toNat + 8) % 8 = 0 := by omega
      simp only [h0nn, h8nn, h0to, h8to, h0mod, h8mod, ↓reduceIte, beq_self_eq_true,
        List.append_nil]
      have hrb := readBytes_add m baseAddr.toNat 8 8
      exact congrArg LoadResult.ok hrb.symm
  | v4f32 =>
      simp only [canonicalLaneOffsets, execScalarLoadBundle, VecShape.elemBytes]
      have h0nn  : ¬ (baseAddr + 0 < 0) := by omega
      have h4nn  : ¬ (baseAddr + 4 < 0) := by omega
      have h8nn  : ¬ (baseAddr + 8 < 0) := by omega
      have h12nn : ¬ (baseAddr + 12 < 0) := by omega
      have h0to  : (baseAddr + 0).toNat = baseAddr.toNat := by omega
      have h4to  : (baseAddr + 4).toNat = baseAddr.toNat + 4 := by omega
      have h8to  : (baseAddr + 8).toNat = baseAddr.toNat + 8 := by omega
      have h12to : (baseAddr + 12).toNat = baseAddr.toNat + 12 := by omega
      have h0mod  : baseAddr.toNat % 4 = 0 := by omega
      have h4mod  : (baseAddr.toNat + 4) % 4 = 0 := by omega
      have h8mod  : (baseAddr.toNat + 8) % 4 = 0 := by omega
      have h12mod : (baseAddr.toNat + 12) % 4 = 0 := by omega
      simp only [h0nn, h4nn, h8nn, h12nn, h0to, h4to, h8to, h12to,
        h0mod, h4mod, h8mod, h12mod, ↓reduceIte, beq_self_eq_true, List.append_nil]
      have h1 := readBytes_add m baseAddr.toNat 4 12
      have h2 := readBytes_add m (baseAddr.toNat + 4) 4 8
      have h3 := readBytes_add m (baseAddr.toNat + 8) 4 4
      have ha1 : baseAddr.toNat + 4 + 4 = baseAddr.toNat + 8 := by omega
      have ha2 : baseAddr.toNat + 8 + 4 = baseAddr.toNat + 12 := by omega
      rw [ha1] at h2
      rw [ha2] at h3
      rw [h3] at h2
      rw [h2] at h1
      exact congrArg LoadResult.ok h1.symm

/-- Helper: Splitting a 16-byte list into two 8-byte halves preserves `writeBytes`. -/
private theorem writeBytes_split_8_8
    (m : GpuMem) (addr : Nat) (payload : List UInt8) (hlen : payload.length = 16) :
    writeBytes (writeBytes m addr (payload.take 8)) (addr + 8) ((payload.drop 8).take 8) =
      writeBytes m addr payload := by
  have htakeLen : (payload.take 8).length = 8 := by simp [hlen]
  have hdropTake : (payload.drop 8).take 8 = payload.drop 8 := by
    apply List.take_of_length_le
    simp [hlen]
  have happ := writeBytes_append m addr (payload.take 8) (payload.drop 8)
  rw [htakeLen, List.take_append_drop] at happ
  rw [hdropTake, ← happ]

/-- Helper: Splitting a 16-byte list into four 4-byte quarters preserves `writeBytes`. -/
private theorem writeBytes_split_4_4_4_4
    (m : GpuMem) (addr : Nat) (payload : List UInt8) (hlen : payload.length = 16) :
    writeBytes
      (writeBytes
        (writeBytes
          (writeBytes m addr (payload.take 4))
          (addr + 4) ((payload.drop 4).take 4))
        (addr + 8) (((payload.drop 4).drop 4).take 4))
      (addr + 12) ((((payload.drop 4).drop 4).drop 4).take 4) =
      writeBytes m addr payload := by
  have ht0 : (payload.take 4).length = 4 := by simp [hlen]
  have ht1 : ((payload.drop 4).take 4).length = 4 := by simp [hlen]
  have ht2 : ((payload.drop 8).take 4).length = 4 := by simp [hlen]
  have hd3 : (payload.drop 12).take 4 = payload.drop 12 := by
    apply List.take_of_length_le
    simp [hlen]
  simp only [List.drop_drop]
  rw [hd3]
  have step1 := writeBytes_append m addr (payload.take 4) ((payload.drop 4).take 4)
  rw [ht0] at step1
  rw [← step1]
  have hlen8 : (payload.take 4 ++ (payload.drop 4).take 4).length = 8 := by
    simp [ht0, ht1]
  have step2 := writeBytes_append m addr (payload.take 4 ++ (payload.drop 4).take 4) ((payload.drop 8).take 4)
  rw [hlen8] at step2
  rw [← step2]
  have hlen12 : ((payload.take 4 ++ (payload.drop 4).take 4) ++ (payload.drop 8).take 4).length = 12 := by
    simp [ht0, ht1, ht2]
  have step3 := writeBytes_append m addr ((payload.take 4 ++ (payload.drop 4).take 4) ++ (payload.drop 8).take 4) (payload.drop 12)
  rw [hlen12] at step3
  rw [← step3]
  have hconcat :
      ((payload.take 4 ++ (payload.drop 4).take 4) ++ (payload.drop 8).take 4) ++ payload.drop 12 =
        payload := by
    have h8 : (payload.drop 8).take 4 ++ payload.drop 12 = payload.drop 8 := by
      have : payload.drop 12 = (payload.drop 8).drop 4 := by simp [List.drop_drop]
      rw [this, List.take_append_drop]
    have h4 : (payload.drop 4).take 4 ++ payload.drop 8 = payload.drop 4 := by
      have : payload.drop 8 = (payload.drop 4).drop 4 := by simp [List.drop_drop]
      rw [this, List.take_append_drop]
    rw [List.append_assoc, h8, List.append_assoc, h4, List.take_append_drop]
  rw [hconcat]

/-- Helper: For any non-negative 16B-aligned base address and 16-byte payload,
    executing the canonical scalar store bundle produces the exact same memory
    state as a single 16B vector store. -/
theorem scalarStoreBundle_eq_writeBytes16
    (shape : VecShape) (baseAddr : Int) (payload : List UInt8) (m : GpuMem)
    (hnn : 0 ≤ baseAddr) (hmod : baseAddr.toNat % 16 = 0) (hlen : payload.length = 16) :
    execScalarStoreBundle shape baseAddr (canonicalLaneOffsets shape) payload m =
      .ok (writeBytes m baseAddr.toNat payload) := by
  cases shape with
  | v2f64 =>
      simp only [canonicalLaneOffsets, execScalarStoreBundle, VecShape.elemBytes]
      have h0nn : ¬ (baseAddr + 0 < 0) := by omega
      have h8nn : ¬ (baseAddr + 8 < 0) := by omega
      have h0to : (baseAddr + 0).toNat = baseAddr.toNat := by omega
      have h8to : (baseAddr + 8).toNat = baseAddr.toNat + 8 := by omega
      have h0mod : baseAddr.toNat % 8 = 0 := by omega
      have h8mod : (baseAddr.toNat + 8) % 8 = 0 := by omega
      simp only [h0nn, h8nn, h0to, h8to, h0mod, h8mod, ↓reduceIte, beq_self_eq_true]
      exact congrArg StoreResult.ok (writeBytes_split_8_8 m baseAddr.toNat payload hlen)
  | v4f32 =>
      simp only [canonicalLaneOffsets, execScalarStoreBundle, VecShape.elemBytes]
      have h0nn  : ¬ (baseAddr + 0 < 0) := by omega
      have h4nn  : ¬ (baseAddr + 4 < 0) := by omega
      have h8nn  : ¬ (baseAddr + 8 < 0) := by omega
      have h12nn : ¬ (baseAddr + 12 < 0) := by omega
      have h0to  : (baseAddr + 0).toNat = baseAddr.toNat := by omega
      have h4to  : (baseAddr + 4).toNat = baseAddr.toNat + 4 := by omega
      have h8to  : (baseAddr + 8).toNat = baseAddr.toNat + 8 := by omega
      have h12to : (baseAddr + 12).toNat = baseAddr.toNat + 12 := by omega
      have h0mod  : baseAddr.toNat % 4 = 0 := by omega
      have h4mod  : (baseAddr.toNat + 4) % 4 = 0 := by omega
      have h8mod  : (baseAddr.toNat + 8) % 4 = 0 := by omega
      have h12mod : (baseAddr.toNat + 12) % 4 = 0 := by omega
      simp only [h0nn, h4nn, h8nn, h12nn, h0to, h4to, h8to, h12to,
        h0mod, h4mod, h8mod, h12mod, ↓reduceIte, beq_self_eq_true]
      exact congrArg StoreResult.ok (writeBytes_split_4_4_4_4 m baseAddr.toNat payload hlen)

/-- Whole-Pass Load Equivalence Theorem: For EVERY candidate (whether lowered to a
    16B coalesced vector load or kept as scalar fallback), executing the lowered
    load is bit-exact identical to executing the unlowered scalar bundle. -/
theorem lowerCoalesced_load_equiv
    (bufs : Nat → BufInfo) (env : GpuEnv) (hValid : EnvValid bufs env)
    (cand : CoalesceCandidate) (m : GpuMem) :
    execLoweredLoad env m (lowerCoalescedAccess bufs cand) =
      execScalarLoadBundle cand.shape (evalAddrExpr env cand.baseExpr) cand.laneOffsets m := by
  unfold lowerCoalescedAccess
  split
  · rename_i hGuard
    simp only [execLoweredLoad]
    rcases canLowerVec16B_guarantees_16B_align bufs env hValid cand hGuard with
      ⟨hSpace, hNN, hMod16, hOffs⟩
    rw [hOffs]
    unfold execVecLoad
    have hNotNeg : ¬ (evalAddrExpr env cand.baseExpr < 0) := by omega
    simp only [hSpace, hNotNeg, hMod16, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
      beq_self_eq_true]
    exact (scalarLoadBundle_eq_readBytes16 cand.shape (evalAddrExpr env cand.baseExpr) m hNN hMod16).symm
  · rfl

/-- Whole-Pass Store Equivalence Theorem: For EVERY candidate and 16-byte payload,
    executing the lowered store produces the exact same byte-for-byte memory state
    as executing the unlowered scalar store bundle. -/
theorem lowerCoalesced_store_equiv
    (bufs : Nat → BufInfo) (env : GpuEnv) (hValid : EnvValid bufs env)
    (cand : CoalesceCandidate) (payload : List UInt8) (hlen : payload.length = 16) (m : GpuMem) :
    execLoweredStore env payload m (lowerCoalescedAccess bufs cand) =
      execScalarStoreBundle cand.shape (evalAddrExpr env cand.baseExpr) cand.laneOffsets payload m := by
  unfold lowerCoalescedAccess
  split
  · rename_i hGuard
    simp only [execLoweredStore]
    rcases canLowerVec16B_guarantees_16B_align bufs env hValid cand hGuard with
      ⟨hSpace, hNN, hMod16, hOffs⟩
    rw [hOffs]
    unfold execVecStore
    have hNotNeg : ¬ (evalAddrExpr env cand.baseExpr < 0) := by omega
    simp only [hSpace, hNotNeg, hMod16, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
      beq_self_eq_true]
    exact (scalarStoreBundle_eq_writeBytes16 cand.shape (evalAddrExpr env cand.baseExpr)
      payload m hNN hMod16 hlen).symm
  · rfl

/-! ## Section 8: Warp-Level 32-Lane Coalescing Invariants -/

/-- Canonical warp-coalesced address expression for a 16-byte vector per thread:
    `bufBase b + (param tid * 16) + const disp`. -/
def warpCoalescedExpr (bufId tidParam : Nat) (disp : Int) : AddrExpr :=
  .add (.add (.bufBase bufId) (.mulConst (.param tidParam) 16)) (.const disp)

/-- Warp-Level Coalescing Alignment Theorem: If buffer `b` has `16 ∣ baseAlign` and
    static displacement `disp` is non-negative and `16`-byte aligned, then the CODEX B12
    guard accepts `warpCoalescedExpr`, and EVERY thread `tid` in a 32-lane warp executes
    a 16B-aligned coalesced transaction within `[base + disp, base + disp + 512)`. -/
theorem warp_coalesced_16b_aligned
    (bufs : Nat → BufInfo) (env : GpuEnv) (hValid : EnvValid bufs env)
    (bufId tidParam : Nat) (disp : Int)
    (hBuf16 : 16 ∣ (bufs bufId).baseAlign)
    (hDispNN : 0 ≤ disp) (hDisp16 : (16 : Int) ∣ disp)
    (hTidWarp : env.paramVal tidParam < 32) :
    hasAlign16B bufs (warpCoalescedExpr bufId tidParam disp) = true ∧
    0 ≤ evalAddrExpr env (warpCoalescedExpr bufId tidParam disp) ∧
    (evalAddrExpr env (warpCoalescedExpr bufId tidParam disp)).toNat % 16 = 0 ∧
    (evalAddrExpr env (warpCoalescedExpr bufId tidParam disp)).toNat + 16 ≤
      (env.bufBase bufId + disp).toNat + 512 := by
  have hBufPos : 0 < (bufs bufId).baseAlign := hValid.1 bufId
  have hBufMax : max 1 (bufs bufId).baseAlign = (bufs bufId).baseAlign := by omega
  have hDispNat16 : 16 ∣ constAlign disp := by
    unfold constAlign
    by_cases hz : disp = 0
    · simp [hz]
    · simp only [beq_iff_eq, hz, ↓reduceIte]
      have hcast : ((disp.natAbs : Nat) : Int) = disp := by omega
      rw [← hcast] at hDisp16
      exact Int.ofNat_dvd.mp hDisp16
  have hGcd1 : 16 ∣ Nat.gcd (max 1 (bufs bufId).baseAlign) (1 * Int.natAbs 16) := by
    rw [hBufMax]
    exact Nat.dvd_gcd hBuf16 (by decide)
  have hGcd2 : 16 ∣ analyzeAlign bufs (warpCoalescedExpr bufId tidParam disp) := by
    simp only [warpCoalescedExpr, analyzeAlign]
    exact Nat.dvd_gcd hGcd1 hDispNat16
  have hPos : 0 < analyzeAlign bufs (warpCoalescedExpr bufId tidParam disp) :=
    analyzeAlign_pos bufs _
  have hGe16 : 16 ≤ analyzeAlign bufs (warpCoalescedExpr bufId tidParam disp) :=
    Nat.le_of_dvd hPos hGcd2
  have hMod0 : analyzeAlign bufs (warpCoalescedExpr bufId tidParam disp) % 16 = 0 :=
    Nat.mod_eq_zero_of_dvd hGcd2
  have hAlign16 : hasAlign16B bufs (warpCoalescedExpr bufId tidParam disp) = true := by
    simp [hasAlign16B, hGe16, hMod0]
  have hNNExpr : isNonNegExpr (warpCoalescedExpr bufId tidParam disp) = true := by
    simp [warpCoalescedExpr, isNonNegExpr, hDispNN]
  have hNN : 0 ≤ evalAddrExpr env (warpCoalescedExpr bufId tidParam disp) :=
    isNonNegExpr_sound bufs env hValid _ hNNExpr
  have hDvd16 : (16 : Int) ∣ evalAddrExpr env (warpCoalescedExpr bufId tidParam disp) :=
    hasAlign16B_sound bufs env hValid _ hAlign16
  have hBaseNN : 0 ≤ env.bufBase bufId := (hValid.2.1 bufId).1
  have hTidNN : 0 ≤ env.paramVal tidParam := hValid.2.2 tidParam
  refine ⟨hAlign16, hNN, toNat_mod_16_eq_zero hNN hDvd16, ?_⟩
  simp only [warpCoalescedExpr, evalAddrExpr]
  omega

/-- Distinct warp lanes accessing `base + tid * 16 + disp` have pairwise disjoint
    16-byte footprints (zero write-write or read-write lane collisions). -/
theorem warp_coalesced_disjoint_lanes
    (base disp tid1 tid2 : Nat) (hNe : tid1 ≠ tid2)
    (off1 off2 : Nat) (h1 : off1 < 16) (h2 : off2 < 16) :
    (base + tid1 * 16 + disp) + off1 ≠ (base + tid2 * 16 + disp) + off2 := by
  omega

/-! ## Section 9: Concrete Positive Witnesses & Negative-Control Counterexamples -/

/-- Test buffer table:
    - Buffer 0: `.global`, 32-byte aligned (satisfies `>= 16B`)
    - Buffer 1: `.global`, 8-byte aligned (valid for scalar `f64`, violates 16B vector guard)
    - Buffer 2: `.global`, 4-byte aligned (valid for scalar `f32`, violates 16B vector guard)
    - Buffer 3: `.shared`, 16-byte aligned (wrong address space for `ld.global.v2.f64`) -/
def testBufs : Nat → BufInfo
  | 0 => ⟨.global, 32⟩
  | 1 => ⟨.global, 8⟩
  | 2 => ⟨.global, 4⟩
  | 3 => ⟨.shared, 16⟩
  | _ => ⟨.global, 16⟩

/-- Concrete valid runtime environment matching `testBufs`:
    - `bufBase 0 = 64` (`32 ∣ 64`, `16 ∣ 64`)
    - `bufBase 1 = 8`  (`8 ∣ 8`, `8 % 16 = 8 ≠ 0`)
    - `bufBase 2 = 20` (`4 ∣ 20`, `20 % 16 = 4 ≠ 0`)
    - `bufBase 3 = 32` (`16 ∣ 32`, `.shared` space)
    - `paramVal 0 = 1` (`tid.x = 1`), `paramVal 1 = 3` (`row = 3`) -/
def testEnv : GpuEnv where
  bufBase
    | 0 => 64
    | 1 => 8
    | 2 => 20
    | 3 => 32
    | _ => 0
  paramVal
    | 0 => 1
    | 1 => 3
    | _ => 0
  condVal _ := true
  opaqueVal _ := 7

/-- Deterministic test memory where byte at `addr` equals `(addr % 251).toUInt8`. -/
def testMem : GpuMem := fun a => UInt8.ofNat (a % 251)

/-! ### Positive Witnesses -/

/-- Positive Witness 1: PTX `ld.global.v2.f64` on `buf0 + tid * 16 + 0` is accepted
    and lowers to `.vec16 .ptxLdGlobalV2F64`, matching scalar `f64` loads bit-for-bit. -/
def posCandPtxV2F64 : CoalesceCandidate :=
  ⟨.ptx, .global, .v2f64, .load, warpCoalescedExpr 0 0 0, [0, 8]⟩

theorem witness_pos1_ptx_v2f64_lowered_and_ok :
    canLowerVec16B testBufs posCandPtxV2F64 = true ∧
    lowerCoalescedAccess testBufs posCandPtxV2F64 =
      .vec16 .ptxLdGlobalV2F64 .global (warpCoalescedExpr 0 0 0) ∧
    (execLoweredLoad testEnv testMem (lowerCoalescedAccess testBufs posCandPtxV2F64)).isOk = true ∧
    execLoweredLoad testEnv testMem (lowerCoalescedAccess testBufs posCandPtxV2F64) =
      execScalarLoadBundle .v2f64 (evalAddrExpr testEnv (warpCoalescedExpr 0 0 0)) [0, 8] testMem := by
  decide

/-- Positive Witness 2: PTX `ld.global.v4.f32` on 2D tiled address
    `buf0 + ((row << 4) + (tid * 16))` lowers to `.vec16 .ptxLdGlobalV4F32`. -/
def posExprTiled2D : AddrExpr :=
  .add (.bufBase 0) (.add (.shlConst (.param 1) 4) (.mulConst (.param 0) 16))

def posCandPtxV4F32 : CoalesceCandidate :=
  ⟨.ptx, .global, .v4f32, .load, posExprTiled2D, [0, 4, 8, 12]⟩

theorem witness_pos2_ptx_v4f32_tiled_lowered_and_ok :
    canLowerVec16B testBufs posCandPtxV4F32 = true ∧
    lowerCoalescedAccess testBufs posCandPtxV4F32 =
      .vec16 .ptxLdGlobalV4F32 .global posExprTiled2D ∧
    (execLoweredLoad testEnv testMem (lowerCoalescedAccess testBufs posCandPtxV4F32)).isOk = true := by
  decide

/-- Positive Witness 3: SPIR-V `OpLoad %v2f64 Aligned 16` on `alignDown16 (buf0 + tid)`
    lowers to `.vec16 .spirvLoadV2F64` and executes without trapping. -/
def posExprAlignDown : AddrExpr :=
  .alignDown16 (.add (.bufBase 0) (.param 0))

def posCandSpirvV2F64 : CoalesceCandidate :=
  ⟨.spirv, .global, .v2f64, .load, posExprAlignDown, [0, 8]⟩

theorem witness_pos3_spirv_v2f64_lowered_and_ok :
    canLowerVec16B testBufs posCandSpirvV2F64 = true ∧
    lowerCoalescedAccess testBufs posCandSpirvV2F64 =
      .vec16 .spirvLoadV2F64 .global posExprAlignDown ∧
    (execLoweredLoad testEnv testMem (lowerCoalescedAccess testBufs posCandSpirvV2F64)).isOk = true := by
  decide

/-! ### Negative-Control Counterexamples (Safety Guards Cannot Be Weakened) -/

/-- Negative Control 1 (8B-only `f64` alignment is insufficient for `ld.global.v2.f64`):
    Buffer 1 has `baseAlign = 8` (`bufBase 1 = 8`), which is valid for scalar `f64`
    loads (`8 % 8 = 0`), but NOT 16B-aligned (`8 % 16 = 8 ≠ 0`).
    Proves: (a) `canLowerVec16B` rejects it and emits `.scalarFallback` (which succeeds),
    and (b) bypassing the 16B guard to force `ld.global.v2.f64` traps with `.trapMisaligned 8 16`. -/
def negCandAlign8Only : CoalesceCandidate :=
  ⟨.ptx, .global, .v2f64, .load, .bufBase 1, [0, 8]⟩

theorem control_neg1_align8_rejected_and_forced_vec_traps :
    canLowerVec16B testBufs negCandAlign8Only = false ∧
    lowerCoalescedAccess testBufs negCandAlign8Only =
      .scalarFallback .ptx .global .v2f64 .load (.bufBase 1) [0, 8] ∧
    (execLoweredLoad testEnv testMem (lowerCoalescedAccess testBufs negCandAlign8Only)).isOk = true ∧
    execVecLoad .global (evalAddrExpr testEnv (.bufBase 1)) testMem = .trapMisaligned 8 16 := by
  decide

/-- Negative Control 2 (4B-only `f32` alignment / `+4` displacement violates `ld.global.v4.f32`):
    `buf0 + 4` has alignment `gcd(32, 4) = 4` (`64 + 4 = 68`, `68 % 16 = 4 ≠ 0`).
    Proves: (a) `canLowerVec16B` rejects it and falls back to scalar `f32`,
    and (b) forcing `ld.global.v4.f32` traps with `.trapMisaligned 68 16`. -/
def negCandAlign4Disp : CoalesceCandidate :=
  ⟨.ptx, .global, .v4f32, .load, .add (.bufBase 0) (.const 4), [0, 4, 8, 12]⟩

theorem control_neg2_align4_disp_rejected_and_forced_vec_traps :
    canLowerVec16B testBufs negCandAlign4Disp = false ∧
    (execLoweredLoad testEnv testMem (lowerCoalescedAccess testBufs negCandAlign4Disp)).isOk = true ∧
    execVecLoad .global (evalAddrExpr testEnv (.add (.bufBase 0) (.const 4))) testMem =
      .trapMisaligned 68 16 := by
  decide

/-- Negative Control 3 (Non-global `.shared` address space rejected even when 16B-aligned):
    Buffer 3 is 16B-aligned (`bufBase 3 = 32`), but resides in `.shared` memory.
    Proves: (a) `canLowerVec16B` rejects lowering to global vector load,
    and (b) forcing `execVecLoad .shared` traps with `.trapWrongAddrSpace .shared`. -/
def negCandSharedSpace : CoalesceCandidate :=
  ⟨.spirv, .shared, .v2f64, .load, .bufBase 3, [0, 8]⟩

theorem control_neg3_shared_space_rejected_and_forced_vec_traps :
    hasAlign16B testBufs (.bufBase 3) = true ∧
    canLowerVec16B testBufs negCandSharedSpace = false ∧
    execVecLoad .shared (evalAddrExpr testEnv (.bufBase 3)) testMem =
      .trapWrongAddrSpace .shared := by
  decide

/-- Negative Control 4 (Stride-8 dynamic thread index `buf0 + tid * 8` traps on odd `tid`):
    For `tid = 1`, `64 + 1 * 8 = 72`, which is 8B-aligned but NOT 16B-aligned (`72 % 16 = 8`).
    Proves: (a) `canLowerVec16B` rejects stride-8 thread indexing fail-closed,
    and (b) forcing SPIR-V `OpLoad %v2f64 Aligned 16` traps with `.trapMisaligned 72 16`. -/
def negExprStride8Tid : AddrExpr :=
  .add (.bufBase 0) (.mulConst (.param 0) 8)

def negCandStride8Tid : CoalesceCandidate :=
  ⟨.spirv, .global, .v2f64, .load, negExprStride8Tid, [0, 8]⟩

theorem control_neg4_stride8_tid_rejected_and_forced_vec_traps :
    canLowerVec16B testBufs negCandStride8Tid = false ∧
    (execLoweredLoad testEnv testMem (lowerCoalescedAccess testBufs negCandStride8Tid)).isOk = true ∧
    execVecLoad .global (evalAddrExpr testEnv negExprStride8Tid) testMem =
      .trapMisaligned 72 16 := by
  decide

/-- Negative Control 5 (Non-contiguous lane offsets `[0, 16]` diverge from `v2.f64`):
    Even when `buf0` is 32B-aligned (`64`), loading scalar `f64` lanes at offsets `0` and `16`
    is NOT contiguous with `[0, 8]`.
    Proves: (a) `canLowerVec16B` rejects `[0, 16]` and emits scalar fallback,
    and (b) forcing `ld.global.v2.f64` returns different bytes than the scalar bundle. -/
def negCandNonContiguous : CoalesceCandidate :=
  ⟨.ptx, .global, .v2f64, .load, .bufBase 0, [0, 16]⟩

theorem control_neg5_noncontiguous_rejected_and_forced_vec_diverges :
    hasAlign16B testBufs (.bufBase 0) = true ∧
    canLowerVec16B testBufs negCandNonContiguous = false ∧
    execVecLoad .global (evalAddrExpr testEnv (.bufBase 0)) testMem ≠
      execScalarLoadBundle .v2f64 (evalAddrExpr testEnv (.bufBase 0)) [0, 16] testMem := by
  decide

end ZedVerify.OptGpuVecCoalescedAlign16BSound
