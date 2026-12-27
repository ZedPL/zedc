/-
  Zero-Trust Lean 4.36.0 Formal Soundness Proofs:
  GPU Effective Address Modular Alignment (`alignMod 8`) &
  SPIR-V Element-Shift vs. PTX Byte-Addressing Equivalence

  Compiler modules formalized:
    - `zed/backend/gpu_full/zir_to_gpu_helpers.zed` (`GH[#align_8] = 8`,
      `check_mem_and_types`, `#unalignedAccess` gate; former analyze_ptrs helper refactored)
    - `zed/backend/gpu_full/zir_to_ptx_lower.zed` (`ptx_mem_op` byte-addressed
      `[%rd_u0 + im]` effective address `base + offset + disp`)
    - `zed/backend/gpu_full/zir_to_spirv_lower.zed` (`spv_emit_inst` SSBO
      `ArrayStride 8` lowering: `OpIAdd` (`offset + disp`) ->
      `OpShiftRightLogical ... 3` (`(offset + disp) / 8`) ->
      `OpUConvert` to `u32` -> `OpAccessChain`)

  Repository: ZedPL/zedc (pure-Zed self-hosted compiler)
  Module: verify/lean/GpuEffectiveAddrAlignSound.lean

  Complete zero-import (`Init` only), zero-trust (`--trust=0 -DwarningAsError=true`),
  kernel-checked formalization (zero `sorry`, zero custom `axiom`, zero
  `native_decide`, zero `unsafe`, zero warnings) covering:

    Part 1 — Modular Alignment Abstract Domain (`AlignMod8`)
      - Flat modular lattice modulo 8 (`bot`, `rem (r : Fin 8)`, `top`)
      - Concrete semantics in both unbounded `Nat` and wrapping 64-bit `UInt64`
        (leveraging `8 ∣ 2^64` so 64-bit wraparound preserves `mod 8` exactly)
      - Soundness of `alignMod8`, `join`, `add`, `sub`, `mul`, `shl`, `bitAndMask`,
        and the static alignment predicate `isAligned8`

    Part 2 — GPU Buffer Base + Dynamic Offset + Immediate Displacement Expressions
      - Structured `OffsetExpr` (constants, variables, `add`, `sub`, `mul`, `shl`,
        `select`) and `GpuEffectiveAddr` (`bufId`, `base`, `offset`, `disp`)
      - Abstract alignment evaluator `OffsetExpr.evalAlign` with soundness proofs
        for both `Nat` (`evalAlign_sound`) and `UInt64` (`evalAlign_sound64`)
      - Static alignment gate `checkEffectiveAddrAlign8`

    Part 3 — SPIR-V Element Shift vs. PTX Byte Addressing Bit-for-Bit Equivalence
      - Unbounded `Nat` proofs: when `base % 8 = 0` and `(offset + disp) % 8 = 0`,
        `(offset + disp) / 8 * 8 = offset + disp` is lossless (and biconditional),
        and `spirvEffectiveAddr = ptxEffectiveAddr` with exact bit-loss remainder
        formula `ptxEffectiveAddr - spirvEffectiveAddr = (offset + disp) % 8`
      - 64-bit `UInt64` bit-for-bit proofs: `((offset + disp) >>> 3) <<< 3 = offset + disp`
        and `spirvEffectiveAddr64 base offset disp = ptxEffectiveAddr64 base offset disp`
      - Lossless `OpUConvert` (`u64 -> u32`) element-index bound (`< 2^32`)
      - Byte-addressed 8-byte word memory load/store semantic equivalence

    Part 4 — Counterexample (`offset = 4, disp = 0`), Controls, Master Theorem & Audits
      - Counterexample `offset = 4, disp = 0`: passes naive displacement-only check
        (`disp % 8 = 0`), loses the low 3 bits (`(4 + 0) / 8 * 8 = 0 ≠ 4`), diverges
        between SPIR-V (`base + 0`) and PTX (`base + 4`) in both `Nat` and `UInt64`,
        and is rejected by `checkEffectiveAddrAlign8`
      - Positive controls: strided `tid <<< 3 + 16`, and complementary unaligned pair
        `offset = 4, disp = 4` (`(4 + 4) % 8 = 0`, accepted by `AlignMod8`)
      - Master soundness theorem `gpu_effective_addr_align_master_sound`
      - `#guard_msgs in #print axioms` zero-trust audits
-/

namespace ZedVerify.GpuEffectiveAddrAlignSound

/-! ## Part 1: Modular Alignment Abstract Domain (`AlignMod8`) -/

/-- Modular alignment domain modulo 8 (`alignMod 8`). -/
inductive AlignMod8 where
  | bot : AlignMod8
  | rem (r : Fin 8) : AlignMod8
  | top : AlignMod8
  deriving DecidableEq, Repr

/-- Exact abstraction of a natural number into `AlignMod8`. -/
def alignMod8 (n : Nat) : AlignMod8 :=
  .rem ⟨n % 8, Nat.mod_lt n (by omega)⟩

/-- Exact abstraction of a 64-bit unsigned integer into `AlignMod8`. -/
def alignMod8U64 (x : UInt64) : AlignMod8 :=
  alignMod8 x.toNat

/-- Concrete `Nat` denotation of `AlignMod8`. -/
def AlignMod8.gamma (a : AlignMod8) (v : Nat) : Prop :=
  match a with
  | .bot => False
  | .rem r => v % 8 = r.val
  | .top => True

/-- Concrete 64-bit `UInt64` denotation of `AlignMod8`. -/
def AlignMod8.gamma64 (a : AlignMod8) (v : UInt64) : Prop :=
  a.gamma v.toNat

/-- Partial order on the flat `AlignMod8` lattice. -/
def AlignMod8.le (a b : AlignMod8) : Prop :=
  match a, b with
  | .bot, _ => True
  | _, .top => True
  | .rem r1, .rem r2 => r1 = r2
  | _, _ => False

/-- Least upper bound (join) on `AlignMod8` for `select` / SSA `phi` merges. -/
def AlignMod8.join (a b : AlignMod8) : AlignMod8 :=
  match a, b with
  | .bot, x => x
  | x, .bot => x
  | .top, _ => .top
  | _, .top => .top
  | .rem r1, .rem r2 => if r1 = r2 then .rem r1 else .top

/-- Abstract addition modulo 8. -/
def AlignMod8.add (a b : AlignMod8) : AlignMod8 :=
  match a, b with
  | .bot, _ => .bot
  | _, .bot => .bot
  | .rem r1, .rem r2 => .rem ⟨(r1.val + r2.val) % 8, Nat.mod_lt _ (by omega)⟩
  | _, _ => .top

/-- Abstract subtraction modulo 8. -/
def AlignMod8.sub (a b : AlignMod8) : AlignMod8 :=
  match a, b with
  | .bot, _ => .bot
  | _, .bot => .bot
  | .rem r1, .rem r2 => .rem ⟨(r1.val + (8 - r2.val)) % 8, Nat.mod_lt _ (by omega)⟩
  | _, _ => .top

/-- Abstract multiplication modulo 8. -/
def AlignMod8.mul (a b : AlignMod8) : AlignMod8 :=
  match a, b with
  | .bot, _ => .bot
  | _, .bot => .bot
  | .rem r1, .rem r2 => .rem ⟨(r1.val * r2.val) % 8, Nat.mod_lt _ (by omega)⟩
  | .rem ⟨0, _⟩, .top => .rem ⟨0, by omega⟩
  | .top, .rem ⟨0, _⟩ => .rem ⟨0, by omega⟩
  | _, _ => .top

/-- Abstract left-shift by constant `k`: any shift `k >= 3` guarantees `0 mod 8`. -/
def AlignMod8.shl (a : AlignMod8) (k : Nat) : AlignMod8 :=
  match a with
  | .bot => .bot
  | .rem r =>
    if k ≥ 3 then
      .rem ⟨0, by omega⟩
    else
      .rem ⟨(r.val * 2 ^ k) % 8, Nat.mod_lt _ (by omega)⟩
  | .top =>
    if k ≥ 3 then .rem ⟨0, by omega⟩ else .top

/-- Abstract bitwise-AND with a constant mask: clearing low 3 bits (`mask % 8 = 0`) guarantees `0 mod 8`. -/
def AlignMod8.bitAndMask (a : AlignMod8) (mask : Nat) : AlignMod8 :=
  match a with
  | .bot => .bot
  | _ => if mask % 8 = 0 then .rem ⟨0, by omega⟩ else .top

/-- Decidable check that an abstract value is guaranteed 8-byte aligned (`≡ 0 (mod 8)`). -/
def AlignMod8.isAligned8 (a : AlignMod8) : Bool :=
  match a with
  | .rem ⟨0, _⟩ => true
  | _ => false

theorem alignMod8_sound (n : Nat) : (alignMod8 n).gamma n := by
  simp [alignMod8, AlignMod8.gamma]

theorem alignMod8U64_sound (x : UInt64) : (alignMod8U64 x).gamma64 x := by
  simp [alignMod8U64, AlignMod8.gamma64, alignMod8_sound]

theorem AlignMod8.le_sound {a b : AlignMod8} {v : Nat}
    (hle : a.le b) (ha : a.gamma v) : b.gamma v := by
  cases a <;> cases b <;> simp_all [AlignMod8.le, AlignMod8.gamma]

theorem AlignMod8.join_sound_left {a b : AlignMod8} {v : Nat}
    (ha : a.gamma v) : (a.join b).gamma v := by
  cases a <;> cases b <;> simp_all [AlignMod8.join, AlignMod8.gamma]
  rename_i r1 r2
  by_cases h : r1 = r2
  · simp [h]
  · simp [h]

theorem AlignMod8.join_sound_right {a b : AlignMod8} {v : Nat}
    (hb : b.gamma v) : (a.join b).gamma v := by
  cases a <;> cases b <;> simp_all [AlignMod8.join, AlignMod8.gamma]
  rename_i r1 r2
  by_cases h : r1 = r2
  · subst h
    simp
  · simp [h]

theorem AlignMod8.add_sound {a b : AlignMod8} {x y : Nat}
    (hx : a.gamma x) (hy : b.gamma y) : (a.add b).gamma (x + y) := by
  cases a <;> cases b <;> simp_all [AlignMod8.add, AlignMod8.gamma]
  omega

theorem AlignMod8.sub_sound {a b : AlignMod8} {x y : Nat}
    (hle : y ≤ x) (hx : a.gamma x) (hy : b.gamma y) : (a.sub b).gamma (x - y) := by
  cases a <;> cases b <;> simp_all [AlignMod8.sub, AlignMod8.gamma]
  omega

theorem AlignMod8.mul_sound {a b : AlignMod8} {x y : Nat}
    (hx : a.gamma x) (hy : b.gamma y) : (a.mul b).gamma (x * y) := by
  cases a with
  | bot => simp [AlignMod8.gamma] at hx
  | rem r1 =>
    cases b with
    | bot => simp [AlignMod8.gamma] at hy
    | rem r2 =>
      simp only [AlignMod8.mul, AlignMod8.gamma] at hx hy ⊢
      rw [Nat.mul_mod, hx, hy]
    | top =>
      rcases r1 with ⟨v1, hv1⟩
      cases v1 with
      | zero =>
        simp only [AlignMod8.mul, AlignMod8.gamma] at hx ⊢
        rw [Nat.mul_mod, hx]
        simp
      | succ _ =>
        simp [AlignMod8.mul, AlignMod8.gamma]
  | top =>
    cases b with
    | bot => simp [AlignMod8.gamma] at hy
    | rem r2 =>
      rcases r2 with ⟨v2, hv2⟩
      cases v2 with
      | zero =>
        simp only [AlignMod8.mul, AlignMod8.gamma] at hy ⊢
        rw [Nat.mul_mod, hy]
        simp
      | succ _ =>
        simp [AlignMod8.mul, AlignMod8.gamma]
    | top => simp [AlignMod8.mul, AlignMod8.gamma]

private theorem pow2_mod8_eq_zero {k : Nat} (hk : k ≥ 3) : 2 ^ k % 8 = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [Nat.pow_add]
  have h8 : (2 ^ 3 : Nat) = 8 := by decide
  rw [h8, Nat.mul_mod]
  simp

theorem AlignMod8.shl_sound {a : AlignMod8} {x k : Nat}
    (hx : a.gamma x) : (a.shl k).gamma (x * 2 ^ k) := by
  cases a with
  | bot => simp [AlignMod8.gamma] at hx
  | rem r =>
    simp only [AlignMod8.shl]
    by_cases hk : k ≥ 3
    · simp only [hk, ↓reduceIte, AlignMod8.gamma]
      rw [Nat.mul_mod, pow2_mod8_eq_zero hk]
      simp
    · simp only [hk, ↓reduceIte, AlignMod8.gamma] at hx ⊢
      rw [Nat.mul_mod, hx, Nat.mul_mod_mod]
  | top =>
    simp only [AlignMod8.shl]
    by_cases hk : k ≥ 3
    · simp only [hk, ↓reduceIte, AlignMod8.gamma]
      rw [Nat.mul_mod, pow2_mod8_eq_zero hk]
      simp
    · simp [hk, AlignMod8.gamma]

theorem AlignMod8.isAligned8_sound {a : AlignMod8} {v : Nat}
    (h : a.isAligned8 = true) (hv : a.gamma v) : v % 8 = 0 := by
  cases a with
  | bot => simp [AlignMod8.isAligned8] at h
  | top => simp [AlignMod8.isAligned8] at h
  | rem r =>
    rcases r with ⟨val, hlt⟩
    cases val with
    | zero => simpa [AlignMod8.gamma] using hv
    | succ _ => simp [AlignMod8.isAligned8] at h

theorem AlignMod8.isAligned8_sound64 {a : AlignMod8} {v : UInt64}
    (h : a.isAligned8 = true) (hv : a.gamma64 v) : v.toNat % 8 = 0 :=
  AlignMod8.isAligned8_sound h hv

/-! ### 64-bit Modular Arithmetic Preservation (`8 ∣ 2^64`) -/

private theorem mod_2pow64_mod8 (n : Nat) : (n % 2 ^ 64) % 8 = n % 8 := by
  have hdvd : 8 ∣ 2 ^ 64 := ⟨2 ^ 61, by decide⟩
  exact Nat.mod_mod_of_dvd n hdvd

private theorem u64_ofNat_toNat_eq (n : Nat) : (UInt64.ofNat n).toNat = n % 2 ^ 64 :=
  UInt64.toNat_ofNat'

theorem u64_add_toNat_mod8 (x y : UInt64) :
    (x + y).toNat % 8 = (x.toNat + y.toNat) % 8 := by
  rw [UInt64.toNat_add, mod_2pow64_mod8]

theorem u64_sub_toNat_mod8 (x y : UInt64) :
    (x - y).toNat % 8 = (x.toNat + (8 - y.toNat % 8)) % 8 := by
  rw [UInt64.toNat_sub, mod_2pow64_mod8]
  have hy : y.toNat < 2 ^ 64 := y.toBitVec.isLt
  omega

theorem u64_mul_toNat_mod8 (x y : UInt64) :
    (x * y).toNat % 8 = (x.toNat * y.toNat) % 8 := by
  rw [UInt64.toNat_mul, mod_2pow64_mod8]

theorem u64_shl_toNat_mod8_of_ge3 (x : UInt64) {k : Nat} (hk3 : k ≥ 3) (hk64 : k < 64) :
    (x <<< UInt64.ofNat k).toNat % 8 = 0 := by
  have hlt : k < 2 ^ 64 := by omega
  have htoNat : (x <<< UInt64.ofNat k).toNat = (x.toNat * 2 ^ k) % 2 ^ 64 := by
    rw [UInt64.toNat_shiftLeft, u64_ofNat_toNat_eq, Nat.mod_eq_of_lt hlt,
        Nat.mod_eq_of_lt hk64, Nat.shiftLeft_eq]
  rw [htoNat, mod_2pow64_mod8, Nat.mul_mod, pow2_mod8_eq_zero hk3]
  simp

theorem u64_shl3_toNat_mod8 (x : UInt64) : (x <<< 3).toNat % 8 = 0 :=
  u64_shl_toNat_mod8_of_ge3 x (k := 3) (by omega) (by omega)

theorem AlignMod8.add_sound64 {a b : AlignMod8} {x y : UInt64}
    (hx : a.gamma64 x) (hy : b.gamma64 y) : (a.add b).gamma64 (x + y) := by
  cases a <;> cases b <;> simp_all [AlignMod8.add, AlignMod8.gamma64, AlignMod8.gamma]
  omega

theorem AlignMod8.sub_sound64 {a b : AlignMod8} {x y : UInt64}
    (hx : a.gamma64 x) (hy : b.gamma64 y) : (a.sub b).gamma64 (x - y) := by
  cases a <;> cases b <;> simp_all [AlignMod8.sub, AlignMod8.gamma64, AlignMod8.gamma]
  · rw [u64_sub_toNat_mod8]
    omega

theorem AlignMod8.mul_sound64 {a b : AlignMod8} {x y : UInt64}
    (hx : a.gamma64 x) (hy : b.gamma64 y) : (a.mul b).gamma64 (x * y) := by
  have hnat := AlignMod8.mul_sound hx hy
  cases h : a.mul b with
  | bot => simp [h, AlignMod8.gamma] at hnat
  | top => simp [AlignMod8.gamma64, AlignMod8.gamma]
  | rem r =>
    simp only [h, AlignMod8.gamma] at hnat
    simp only [AlignMod8.gamma64, AlignMod8.gamma, u64_mul_toNat_mod8, hnat]

theorem AlignMod8.shl_sound64 {a : AlignMod8} {x : UInt64} {k : Nat} (hk : k < 64)
    (hx : a.gamma64 x) : (a.shl k).gamma64 (x <<< UInt64.ofNat k) := by
  have hlt : k < 2 ^ 64 := by omega
  have htoNat : (x <<< UInt64.ofNat k).toNat = (x.toNat * 2 ^ k) % 2 ^ 64 := by
    rw [UInt64.toNat_shiftLeft, u64_ofNat_toNat_eq, Nat.mod_eq_of_lt hlt,
        Nat.mod_eq_of_lt hk, Nat.shiftLeft_eq]
  have hnat := AlignMod8.shl_sound (k := k) hx
  cases h : a.shl k with
  | bot => simp [h, AlignMod8.gamma] at hnat
  | top => simp [AlignMod8.gamma64, AlignMod8.gamma]
  | rem r =>
    simp only [h, AlignMod8.gamma] at hnat
    simp only [AlignMod8.gamma64, AlignMod8.gamma, htoNat, mod_2pow64_mod8, hnat]


/-! ## Part 2: GPU Effective Address Expressions (`base + offset + disp`) -/

/-- Dynamic byte-offset expression AST mirroring Low-ZIR GPU pointer offset arithmetic. -/
inductive OffsetExpr where
  | const (c : Nat) : OffsetExpr
  | var (id : Nat) : OffsetExpr
  | add (e1 e2 : OffsetExpr) : OffsetExpr
  | sub (e1 e2 : OffsetExpr) : OffsetExpr
  | mul (e1 e2 : OffsetExpr) : OffsetExpr
  | shl (e : OffsetExpr) (k : Nat) : OffsetExpr
  | select (condId : Nat) (t f : OffsetExpr) : OffsetExpr
  deriving Repr

/-- GPU effective memory address: buffer base + dynamic byte offset + immediate displacement. -/
structure GpuEffectiveAddr where
  bufId : Nat
  base : Nat
  offset : OffsetExpr
  disp : Nat
  deriving Repr

/-- Concrete `Nat` evaluation of a dynamic offset expression. -/
def OffsetExpr.eval (env : Nat → Nat) (cenv : Nat → Bool) : OffsetExpr → Nat
  | .const c => c
  | .var id => env id
  | .add e1 e2 => e1.eval env cenv + e2.eval env cenv
  | .sub e1 e2 => e1.eval env cenv - e2.eval env cenv
  | .mul e1 e2 => e1.eval env cenv * e2.eval env cenv
  | .shl e k => e.eval env cenv * 2 ^ k
  | .select cid t f => if cenv cid then t.eval env cenv else f.eval env cenv

/-- No-underflow predicate for `Nat` subtraction in `OffsetExpr`. -/
def OffsetExpr.noSubUnderflow (env : Nat → Nat) (cenv : Nat → Bool) : OffsetExpr → Prop
  | .const _ => True
  | .var _ => True
  | .add e1 e2 => e1.noSubUnderflow env cenv ∧ e2.noSubUnderflow env cenv
  | .sub e1 e2 =>
      e1.noSubUnderflow env cenv ∧ e2.noSubUnderflow env cenv ∧
      e2.eval env cenv ≤ e1.eval env cenv
  | .mul e1 e2 => e1.noSubUnderflow env cenv ∧ e2.noSubUnderflow env cenv
  | .shl e _ => e.noSubUnderflow env cenv
  | .select cid t f => if cenv cid then t.noSubUnderflow env cenv else f.noSubUnderflow env cenv

/-- Concrete 64-bit `UInt64` evaluation of a dynamic offset expression. -/
def OffsetExpr.eval64 (env : Nat → UInt64) (cenv : Nat → Bool) : OffsetExpr → UInt64
  | .const c => UInt64.ofNat c
  | .var id => env id
  | .add e1 e2 => e1.eval64 env cenv + e2.eval64 env cenv
  | .sub e1 e2 => e1.eval64 env cenv - e2.eval64 env cenv
  | .mul e1 e2 => e1.eval64 env cenv * e2.eval64 env cenv
  | .shl e k => e.eval64 env cenv <<< UInt64.ofNat k
  | .select cid t f => if cenv cid then t.eval64 env cenv else f.eval64 env cenv

/-- Well-formed shift-amount predicate (`k < 64`) for 64-bit GPU shifts. -/
def OffsetExpr.shiftsLt64 : OffsetExpr → Prop
  | .const _ => True
  | .var _ => True
  | .add e1 e2 => e1.shiftsLt64 ∧ e2.shiftsLt64
  | .sub e1 e2 => e1.shiftsLt64 ∧ e2.shiftsLt64
  | .mul e1 e2 => e1.shiftsLt64 ∧ e2.shiftsLt64
  | .shl e k => e.shiftsLt64 ∧ k < 64
  | .select _ t f => t.shiftsLt64 ∧ f.shiftsLt64

/-- Abstract modular alignment evaluation (`alignMod 8`) of a dynamic offset expression. -/
def OffsetExpr.evalAlign (aenv : Nat → AlignMod8) : OffsetExpr → AlignMod8
  | .const c => alignMod8 c
  | .var id => aenv id
  | .add e1 e2 => (e1.evalAlign aenv).add (e2.evalAlign aenv)
  | .sub e1 e2 => (e1.evalAlign aenv).sub (e2.evalAlign aenv)
  | .mul e1 e2 => (e1.evalAlign aenv).mul (e2.evalAlign aenv)
  | .shl e k => (e.evalAlign aenv).shl k
  | .select _ t f => (t.evalAlign aenv).join (f.evalAlign aenv)

/-- Environment soundness in `Nat`. -/
def EnvSatisfies (aenv : Nat → AlignMod8) (env : Nat → Nat) : Prop :=
  ∀ id, (aenv id).gamma (env id)

/-- Environment soundness in `UInt64`. -/
def EnvSatisfies64 (aenv : Nat → AlignMod8) (env : Nat → UInt64) : Prop :=
  ∀ id, (aenv id).gamma64 (env id)

/-- Soundness of `OffsetExpr.evalAlign` with respect to `Nat` evaluation. -/
theorem OffsetExpr.evalAlign_sound (e : OffsetExpr)
    (aenv : Nat → AlignMod8) (env : Nat → Nat) (cenv : Nat → Bool)
    (henv : EnvSatisfies aenv env) (hsub : e.noSubUnderflow env cenv) :
    (e.evalAlign aenv).gamma (e.eval env cenv) := by
  induction e with
  | const c => exact alignMod8_sound c
  | var id => exact henv id
  | add e1 e2 ih1 ih2 =>
    exact AlignMod8.add_sound (ih1 hsub.1) (ih2 hsub.2)
  | sub e1 e2 ih1 ih2 =>
    exact AlignMod8.sub_sound hsub.2.2 (ih1 hsub.1) (ih2 hsub.2.1)
  | mul e1 e2 ih1 ih2 =>
    exact AlignMod8.mul_sound (ih1 hsub.1) (ih2 hsub.2)
  | shl e k ih =>
    exact AlignMod8.shl_sound (ih hsub)
  | select cid t f iht ihf =>
    simp only [OffsetExpr.evalAlign, OffsetExpr.eval]
    cases hc : cenv cid
    · simp only [Bool.false_eq_true, ↓reduceIte]
      simp only [OffsetExpr.noSubUnderflow, hc, Bool.false_eq_true, ↓reduceIte] at hsub
      exact AlignMod8.join_sound_right (ihf hsub)
    · simp only [↓reduceIte]
      simp only [OffsetExpr.noSubUnderflow, hc, ↓reduceIte] at hsub
      exact AlignMod8.join_sound_left (iht hsub)

/-- Unconditional soundness of `OffsetExpr.evalAlign` with respect to wrapping `UInt64` evaluation. -/
theorem OffsetExpr.evalAlign_sound64 (e : OffsetExpr)
    (aenv : Nat → AlignMod8) (env : Nat → UInt64) (cenv : Nat → Bool)
    (henv : EnvSatisfies64 aenv env) (hsh : e.shiftsLt64) :
    (e.evalAlign aenv).gamma64 (e.eval64 env cenv) := by
  induction e with
  | const c =>
    simp only [OffsetExpr.evalAlign, OffsetExpr.eval64, alignMod8, AlignMod8.gamma64,
               AlignMod8.gamma, u64_ofNat_toNat_eq, mod_2pow64_mod8]
  | var id => exact henv id
  | add e1 e2 ih1 ih2 =>
    exact AlignMod8.add_sound64 (ih1 hsh.1) (ih2 hsh.2)
  | sub e1 e2 ih1 ih2 =>
    exact AlignMod8.sub_sound64 (ih1 hsh.1) (ih2 hsh.2)
  | mul e1 e2 ih1 ih2 =>
    exact AlignMod8.mul_sound64 (ih1 hsh.1) (ih2 hsh.2)
  | shl e k ih =>
    exact AlignMod8.shl_sound64 hsh.2 (ih hsh.1)
  | select cid t f iht ihf =>
    simp only [OffsetExpr.evalAlign, OffsetExpr.eval64]
    cases cenv cid
    · exact AlignMod8.join_sound_right (ihf hsh.2)
    · exact AlignMod8.join_sound_left (iht hsh.1)

/-- Static modular alignment gate for a GPU effective address (`base % 8 = 0` and `(offset + disp) % 8 = 0`). -/
def checkEffectiveAddrAlign8 (aenv : Nat → AlignMod8) (addr : GpuEffectiveAddr) : Bool :=
  (alignMod8 addr.base).isAligned8 &&
  ((addr.offset.evalAlign aenv).add (alignMod8 addr.disp)).isAligned8


/-! ## Part 3: SPIR-V Element Shift vs. PTX Byte Addressing Bit-for-Bit Equivalence -/

/-- PTX effective byte address: `base + (offset + disp)` (`[%rd_u0 + im]`). -/
def ptxEffectiveAddr (base offset disp : Nat) : Nat :=
  base + (offset + disp)

/-- SPIR-V 8-byte element index: `(offset + disp) / 8` (`OpIAdd` + `OpShiftRightLogical ... 3`). -/
def spirvElemIdx (offset disp : Nat) : Nat :=
  (offset + disp) / 8

/-- SPIR-V effective byte address for an `ArrayStride 8` SSBO: `base + ((offset + disp) / 8) * 8`. -/
def spirvEffectiveAddr (base offset disp : Nat) : Nat :=
  base + spirvElemIdx offset disp * 8

/-- Core arithmetic theorem: SPIR-V element shift `(offset + disp) / 8 * 8` is lossless when `(offset + disp) % 8 = 0`. -/
theorem spirv_elem_shift_lossless (offset disp : Nat)
    (halign : (offset + disp) % 8 = 0) :
    (offset + disp) / 8 * 8 = offset + disp := by
  omega

/-- Necessary and sufficient condition for lossless SPIR-V element shift. -/
theorem spirv_elem_shift_lossless_iff (offset disp : Nat) :
    (offset + disp) / 8 * 8 = offset + disp ↔ (offset + disp) % 8 = 0 := by
  omega

/-- Exact byte-loss equation: SPIR-V drops precisely `(offset + disp) % 8` low bits relative to PTX. -/
theorem ptx_minus_spirv_eq_rem (base offset disp : Nat) :
    ptxEffectiveAddr base offset disp - spirvEffectiveAddr base offset disp = (offset + disp) % 8 := by
  simp only [ptxEffectiveAddr, spirvEffectiveAddr, spirvElemIdx]
  omega

/-- Main `Nat` equivalence theorem: when `base % 8 = 0` and `(offset + disp) % 8 = 0`,
    SPIR-V element-shift addressing is lossless, matches PTX byte addressing exactly,
    and yields an 8-byte aligned effective address. -/
theorem spirv_matches_ptx_nat (base offset disp : Nat)
    (hbase : base % 8 = 0) (hoff : (offset + disp) % 8 = 0) :
    (offset + disp) / 8 * 8 = offset + disp ∧
    spirvEffectiveAddr base offset disp = ptxEffectiveAddr base offset disp ∧
    ptxEffectiveAddr base offset disp % 8 = 0 := by
  simp only [spirvEffectiveAddr, spirvElemIdx, ptxEffectiveAddr]
  omega

/-! ### 64-bit `UInt64` Bit-for-Bit Equivalence (PTX `.b64` vs. SPIR-V `OpIAdd` + `OpShiftRightLogical 3`) -/

/-- PTX 64-bit byte address: `base + (offset + disp)` (`add.s64` / `[%rd_u0 + im]`). -/
def ptxEffectiveAddr64 (base offset disp : UInt64) : UInt64 :=
  base + (offset + disp)

/-- SPIR-V 64-bit element index: `(offset + disp) >>> 3` (`OpShiftRightLogical` by `SC[#i3]`). -/
def spirvElemIdx64 (offset disp : UInt64) : UInt64 :=
  (offset + disp) >>> 3

/-- SPIR-V 64-bit effective byte address (`ArrayStride 8`): `base + (((offset + disp) >>> 3) <<< 3)`. -/
def spirvEffectiveAddr64 (base offset disp : UInt64) : UInt64 :=
  base + (spirvElemIdx64 offset disp <<< 3)

private theorem u64_shr3_toNat (x : UInt64) : (x >>> 3).toNat = x.toNat / 8 := by
  rw [UInt64.toNat_shiftRight]
  have h3 : (3 : UInt64).toNat % 64 = 3 := by decide
  rw [h3, Nat.shiftRight_eq_div_pow]

private theorem u64_shr3_shl3_toNat (x : UInt64) :
    ((x >>> 3) <<< 3).toNat = (x.toNat / 8) * 8 := by
  rw [UInt64.toNat_shiftLeft]
  have h3 : (3 : UInt64).toNat % 64 = 3 := by decide
  rw [h3, Nat.shiftLeft_eq, u64_shr3_toNat]
  have hlt : (x.toNat / 8) * 2 ^ 3 < 2 ^ 64 := by
    have hx : x.toNat < 2 ^ 64 := x.toBitVec.isLt
    omega
  rw [Nat.mod_eq_of_lt hlt]

/-- 64-bit lossless shift theorem: `((offset + disp) >>> 3) <<< 3 = offset + disp` when `(offset + disp) % 8 = 0`. -/
theorem spirv_shift_lossless_u64 (offset disp : UInt64)
    (halign : (offset + disp).toNat % 8 = 0) :
    ((offset + disp) >>> 3) <<< 3 = offset + disp := by
  apply UInt64.eq_of_toBitVec_eq
  apply BitVec.eq_of_toNat_eq
  change (((offset + disp) >>> 3) <<< 3).toNat = (offset + disp).toNat
  rw [u64_shr3_shl3_toNat]
  omega

/-- Biconditional 64-bit lossless shift characterization. -/
theorem spirv_shift_lossless_u64_iff (offset disp : UInt64) :
    ((offset + disp) >>> 3) <<< 3 = offset + disp ↔ (offset + disp).toNat % 8 = 0 := by
  constructor
  · intro h
    have hnat : (((offset + disp) >>> 3) <<< 3).toNat = (offset + disp).toNat :=
      congrArg UInt64.toNat h
    rw [u64_shr3_shl3_toNat] at hnat
    omega
  · exact spirv_shift_lossless_u64 offset disp

/-- Main 64-bit bit-for-bit equivalence theorem: when `base % 8 = 0` and `(offset + disp) % 8 = 0`,
    SPIR-V element-shift addressing is lossless and equals PTX byte addressing bit-for-bit. -/
theorem spirv_matches_ptx_u64_bit_exact (base offset disp : UInt64)
    (hbase : base.toNat % 8 = 0) (hoff : (offset + disp).toNat % 8 = 0) :
    ((offset + disp) >>> 3) <<< 3 = offset + disp ∧
    spirvEffectiveAddr64 base offset disp = ptxEffectiveAddr64 base offset disp ∧
    (ptxEffectiveAddr64 base offset disp).toNat % 8 = 0 := by
  have hloss := spirv_shift_lossless_u64 offset disp hoff
  refine ⟨hloss, ?_, ?_⟩
  · simp only [spirvEffectiveAddr64, spirvElemIdx64, ptxEffectiveAddr64, hloss]
  · simp only [ptxEffectiveAddr64, u64_add_toNat_mod8]
    omega

/-- SPIR-V `OpUConvert` (`u64 -> u32`) on element index `e64 = (offset + disp) >>> 3` is lossless
    whenever the byte offset fits in 32-bit element space (`(offset + disp).toNat / 8 < 2^32`). -/
theorem spirv_uconvert_u32_lossless (offset disp : UInt64)
    (hbound : (offset + disp).toNat / 8 < UInt32.size) :
    (spirvElemIdx64 offset disp).toUInt32.toNat = (offset + disp).toNat / 8 := by
  simp only [spirvElemIdx64, UInt64.toNat_toUInt32, u64_shr3_toNat]
  exact Nat.mod_eq_of_lt hbound

/-! ### Byte-Addressed 8-Byte GPU Memory Model Equivalence -/

/-- Byte-addressed 64-bit GPU global memory. -/
abbrev GpuByteMem := UInt64 → UInt8

/-- Read an 8-byte little-endian word from byte-addressed GPU memory. -/
def loadWord64 (mem : GpuByteMem) (addr : UInt64) : List UInt8 :=
  [ mem addr, mem (addr + 1), mem (addr + 2), mem (addr + 3),
    mem (addr + 4), mem (addr + 5), mem (addr + 6), mem (addr + 7) ]

/-- Store one byte into byte-addressed GPU memory. -/
def storeByte (mem : GpuByteMem) (addr : UInt64) (b : UInt8) : GpuByteMem :=
  fun a => if a = addr then b else mem a

theorem spirv_ptx_loadWord64_equiv (mem : GpuByteMem) (base offset disp : UInt64)
    (hbase : base.toNat % 8 = 0) (hoff : (offset + disp).toNat % 8 = 0) :
    loadWord64 mem (spirvEffectiveAddr64 base offset disp) =
    loadWord64 mem (ptxEffectiveAddr64 base offset disp) := by
  have heq := (spirv_matches_ptx_u64_bit_exact base offset disp hbase hoff).2.1
  rw [heq]

/-! ### End-to-End Static Alignment Gate Soundness -/

/-- If `checkEffectiveAddrAlign8` accepts `addr` under `aenv`, then for every concrete
    `Nat` valuation satisfying `aenv` (without subtraction underflow), SPIR-V element shift
    is lossless and matches PTX byte addressing bit-for-bit. -/
theorem checkEffectiveAddrAlign8_sound_nat (aenv : Nat → AlignMod8) (addr : GpuEffectiveAddr)
    (env : Nat → Nat) (cenv : Nat → Bool)
    (hcheck : checkEffectiveAddrAlign8 aenv addr = true)
    (henv : EnvSatisfies aenv env)
    (hsub : addr.offset.noSubUnderflow env cenv) :
    let off := addr.offset.eval env cenv
    addr.base % 8 = 0 ∧
    (off + addr.disp) % 8 = 0 ∧
    (off + addr.disp) / 8 * 8 = off + addr.disp ∧
    spirvEffectiveAddr addr.base off addr.disp = ptxEffectiveAddr addr.base off addr.disp := by
  simp only [checkEffectiveAddrAlign8, Bool.and_eq_true] at hcheck
  have hbase : addr.base % 8 = 0 :=
    AlignMod8.isAligned8_sound hcheck.1 (alignMod8_sound addr.base)
  have hoff_gamma : (addr.offset.evalAlign aenv).gamma (addr.offset.eval env cenv) :=
    OffsetExpr.evalAlign_sound addr.offset aenv env cenv henv hsub
  have hsum_gamma : ((addr.offset.evalAlign aenv).add (alignMod8 addr.disp)).gamma
      (addr.offset.eval env cenv + addr.disp) :=
    AlignMod8.add_sound hoff_gamma (alignMod8_sound addr.disp)
  have hoff : (addr.offset.eval env cenv + addr.disp) % 8 = 0 :=
    AlignMod8.isAligned8_sound hcheck.2 hsum_gamma
  have hmain := spirv_matches_ptx_nat addr.base (addr.offset.eval env cenv) addr.disp hbase hoff
  exact ⟨hbase, hoff, hmain.1, hmain.2.1⟩

/-- If `checkEffectiveAddrAlign8` accepts `addr` under `aenv`, then for every concrete
    64-bit `UInt64` valuation satisfying `aenv`, SPIR-V element shift is lossless and
    matches PTX byte addressing bit-for-bit (even across 64-bit wraparound). -/
theorem checkEffectiveAddrAlign8_sound_u64 (aenv : Nat → AlignMod8) (addr : GpuEffectiveAddr)
    (env : Nat → UInt64) (cenv : Nat → Bool)
    (hcheck : checkEffectiveAddrAlign8 aenv addr = true)
    (henv : EnvSatisfies64 aenv env)
    (hsh : addr.offset.shiftsLt64) :
    let base64 := UInt64.ofNat addr.base
    let off64 := addr.offset.eval64 env cenv
    let disp64 := UInt64.ofNat addr.disp
    base64.toNat % 8 = 0 ∧
    (off64 + disp64).toNat % 8 = 0 ∧
    ((off64 + disp64) >>> 3) <<< 3 = off64 + disp64 ∧
    spirvEffectiveAddr64 base64 off64 disp64 = ptxEffectiveAddr64 base64 off64 disp64 := by
  simp only [checkEffectiveAddrAlign8, Bool.and_eq_true] at hcheck
  have hbase_nat : addr.base % 8 = 0 :=
    AlignMod8.isAligned8_sound hcheck.1 (alignMod8_sound addr.base)
  have hbase64 : (UInt64.ofNat addr.base).toNat % 8 = 0 := by
    rw [u64_ofNat_toNat_eq, mod_2pow64_mod8, hbase_nat]
  have hoff_gamma : (addr.offset.evalAlign aenv).gamma64 (addr.offset.eval64 env cenv) :=
    OffsetExpr.evalAlign_sound64 addr.offset aenv env cenv henv hsh
  have hdisp_gamma : (alignMod8 addr.disp).gamma64 (UInt64.ofNat addr.disp) := by
    simp only [alignMod8, AlignMod8.gamma64, AlignMod8.gamma, u64_ofNat_toNat_eq, mod_2pow64_mod8]
  have hsum_gamma : ((addr.offset.evalAlign aenv).add (alignMod8 addr.disp)).gamma64
      (addr.offset.eval64 env cenv + UInt64.ofNat addr.disp) :=
    AlignMod8.add_sound64 hoff_gamma hdisp_gamma
  have hoff64 : (addr.offset.eval64 env cenv + UInt64.ofNat addr.disp).toNat % 8 = 0 :=
    AlignMod8.isAligned8_sound64 hcheck.2 hsum_gamma
  have hmain := spirv_matches_ptx_u64_bit_exact
    (UInt64.ofNat addr.base) (addr.offset.eval64 env cenv) (UInt64.ofNat addr.disp) hbase64 hoff64
  exact ⟨hbase64, hoff64, hmain.1, hmain.2.1⟩


/-! ## Part 4: Counterexample (`offset = 4, disp = 0`), Controls & Master Theorem -/

/-- Counterexample in `Nat`: `offset = 4, disp = 0` passes a naive displacement-only
    check (`disp % 8 = 0`), yet SPIR-V element shift `(4 + 0) / 8 * 8 = 0 ≠ 4` loses
    the low 3 bits (4 bytes) and diverges from PTX byte addressing (`base` vs `base + 4`). -/
theorem counterexample_offset4_disp0_nat (base : Nat) :
    (0 : Nat) % 8 = 0 ∧
    (4 + 0) % 8 = 4 ∧
    (4 + 0) / 8 * 8 = 0 ∧
    (4 + 0) / 8 * 8 ≠ 4 + 0 ∧
    spirvEffectiveAddr base 4 0 = base ∧
    ptxEffectiveAddr base 4 0 = base + 4 ∧
    spirvEffectiveAddr base 4 0 ≠ ptxEffectiveAddr base 4 0 := by
  refine ⟨by decide, by decide, by decide, by decide, ?_, ?_, ?_⟩
  · simp [spirvEffectiveAddr, spirvElemIdx]
  · simp [ptxEffectiveAddr]
  · simp [spirvEffectiveAddr, spirvElemIdx, ptxEffectiveAddr]

/-- Counterexample in 64-bit `UInt64`: `offset = 4, disp = 0` loses bits under
    `(((4 : UInt64) + 0) >>> 3) <<< 3 = 0 ≠ 4` and causes SPIR-V to access `base`
    instead of PTX's `base + 4` for every 64-bit buffer base address. -/
theorem counterexample_offset4_disp0_u64 (base : UInt64) :
    ((4 : UInt64) + 0) >>> 3 = 0 ∧
    (((4 : UInt64) + 0) >>> 3) <<< 3 = 0 ∧
    (((4 : UInt64) + 0) >>> 3) <<< 3 ≠ (4 : UInt64) + 0 ∧
    spirvEffectiveAddr64 base 4 0 = base ∧
    ptxEffectiveAddr64 base 4 0 = base + 4 ∧
    spirvEffectiveAddr64 base 4 0 ≠ ptxEffectiveAddr64 base 4 0 := by
  have h1 : ((4 : UInt64) + 0) >>> 3 = 0 := by decide
  have h2 : (((4 : UInt64) + 0) >>> 3) <<< 3 = 0 := by decide
  have h3 : (((4 : UInt64) + 0) >>> 3) <<< 3 ≠ (4 : UInt64) + 0 := by decide
  have hspv : spirvEffectiveAddr64 base 4 0 = base := by
    simp [spirvEffectiveAddr64, spirvElemIdx64]
  have hptx : ptxEffectiveAddr64 base 4 0 = base + 4 := by
    simp [ptxEffectiveAddr64]
  have hneq : spirvEffectiveAddr64 base 4 0 ≠ ptxEffectiveAddr64 base 4 0 := by
    rw [hspv, hptx]
    intro heq
    have hnat : base.toNat = (base + 4).toNat := congrArg UInt64.toNat heq
    rw [UInt64.toNat_add] at hnat
    have h4 : (4 : UInt64).toNat = 4 := by decide
    have hlt : base.toNat < 2 ^ 64 := base.toBitVec.isLt
    rw [h4] at hnat
    omega
  exact ⟨h1, h2, h3, hspv, hptx, hneq⟩

/-- The `alignMod 8` static alignment gate rejects the `offset = 4, disp = 0` counterexample. -/
theorem counterexample_offset4_disp0_rejected :
    let addr : GpuEffectiveAddr := { bufId := 0, base := 0x1000, offset := .const 4, disp := 0 }
    checkEffectiveAddrAlign8 (fun _ => .top) addr = false := by
  decide

/-- Positive control 1: standard GPU kernel stride `offset = tid << 3`, `disp = 16`, `base = 0x1000`
    passes `checkEffectiveAddrAlign8` even when `tid` has unknown alignment (`.top`). -/
theorem pos_ctrl_strided_tid_shl3_accepted :
    let addr : GpuEffectiveAddr := { bufId := 0, base := 0x1000, offset := .shl (.var 0) 3, disp := 16 }
    checkEffectiveAddrAlign8 (fun _ => .top) addr = true := by
  decide

/-- Positive control 2: complementary unaligned pair `offset = 4, disp = 4` sums to `8 ≡ 0 (mod 8)`,
    so `alignMod 8` accepts it and SPIR-V matches PTX bit-for-bit. -/
theorem pos_ctrl_complementary_offset4_disp4_accepted :
    let addr : GpuEffectiveAddr := { bufId := 0, base := 0x2000, offset := .const 4, disp := 4 }
    checkEffectiveAddrAlign8 (fun _ => .top) addr = true ∧
    (4 + 4) / 8 * 8 = 4 + 4 ∧
    spirvEffectiveAddr 0x2000 4 4 = ptxEffectiveAddr 0x2000 4 4 := by
  refine ⟨by decide, by decide, by decide⟩

/-- Unified Master Soundness Theorem for GPU Effective Address Modular Alignment (`alignMod 8`):
    1. When `base % 8 = 0` and `(offset + disp) % 8 = 0`, SPIR-V element shift is lossless and
       matches PTX byte addressing in `Nat`.
    2. When `base % 8 = 0` and `(offset + disp) % 8 = 0`, SPIR-V 64-bit shift-right/left is
       lossless and matches PTX 64-bit byte addressing bit-for-bit.
    3. Every `GpuEffectiveAddr` passing `checkEffectiveAddrAlign8` enjoys bit-exact PTX/SPIR-V
       equivalence under all concrete `UInt64` valuations.
    4. Counterexample `offset = 4, disp = 0` loses bits and diverges between SPIR-V and PTX,
       while `checkEffectiveAddrAlign8` statically rejects it. -/
theorem gpu_effective_addr_align_master_sound :
    (∀ base offset disp : Nat,
      base % 8 = 0 → (offset + disp) % 8 = 0 →
      (offset + disp) / 8 * 8 = offset + disp ∧
      spirvEffectiveAddr base offset disp = ptxEffectiveAddr base offset disp) ∧
    (∀ base offset disp : UInt64,
      base.toNat % 8 = 0 → (offset + disp).toNat % 8 = 0 →
      ((offset + disp) >>> 3) <<< 3 = offset + disp ∧
      spirvEffectiveAddr64 base offset disp = ptxEffectiveAddr64 base offset disp) ∧
    (∀ (aenv : Nat → AlignMod8) (addr : GpuEffectiveAddr) (env : Nat → UInt64) (cenv : Nat → Bool),
      checkEffectiveAddrAlign8 aenv addr = true →
      EnvSatisfies64 aenv env →
      addr.offset.shiftsLt64 →
      spirvEffectiveAddr64 (UInt64.ofNat addr.base) (addr.offset.eval64 env cenv) (UInt64.ofNat addr.disp) =
      ptxEffectiveAddr64 (UInt64.ofNat addr.base) (addr.offset.eval64 env cenv) (UInt64.ofNat addr.disp)) ∧
    ((4 + 0) / 8 * 8 ≠ 4 + 0 ∧
      ∀ base : UInt64, spirvEffectiveAddr64 base 4 0 ≠ ptxEffectiveAddr64 base 4 0) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro base offset disp hbase hoff
    have h := spirv_matches_ptx_nat base offset disp hbase hoff
    exact ⟨h.1, h.2.1⟩
  · intro base offset disp hbase hoff
    have h := spirv_matches_ptx_u64_bit_exact base offset disp hbase hoff
    exact ⟨h.1, h.2.1⟩
  · intro aenv addr env cenv hcheck henv hsh
    exact (checkEffectiveAddrAlign8_sound_u64 aenv addr env cenv hcheck henv hsh).2.2.2
  · refine ⟨by decide, fun base => (counterexample_offset4_disp0_u64 base).2.2.2.2.2⟩


/-! ## Zero-Trust Axiom Audits -/

/--
info: 'ZedVerify.GpuEffectiveAddrAlignSound.spirv_elem_shift_lossless' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in #print axioms spirv_elem_shift_lossless

/--
info: 'ZedVerify.GpuEffectiveAddrAlignSound.spirv_matches_ptx_nat' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms spirv_matches_ptx_nat

/--
info: 'ZedVerify.GpuEffectiveAddrAlignSound.spirv_matches_ptx_u64_bit_exact' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in #print axioms spirv_matches_ptx_u64_bit_exact

/--
info: 'ZedVerify.GpuEffectiveAddrAlignSound.checkEffectiveAddrAlign8_sound_nat' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms checkEffectiveAddrAlign8_sound_nat

/--
info: 'ZedVerify.GpuEffectiveAddrAlignSound.checkEffectiveAddrAlign8_sound_u64' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in #print axioms checkEffectiveAddrAlign8_sound_u64

/--
info: 'ZedVerify.GpuEffectiveAddrAlignSound.counterexample_offset4_disp0_nat' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms counterexample_offset4_disp0_nat

/--
info: 'ZedVerify.GpuEffectiveAddrAlignSound.counterexample_offset4_disp0_u64' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in #print axioms counterexample_offset4_disp0_u64

/--
info: 'ZedVerify.GpuEffectiveAddrAlignSound.gpu_effective_addr_align_master_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms gpu_effective_addr_align_master_sound

end ZedVerify.GpuEffectiveAddrAlignSound
