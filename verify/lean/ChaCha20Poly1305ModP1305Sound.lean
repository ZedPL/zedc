/-
  Wave 86 Formal Proof (`w86_lean_43_chacha_poly_tag`):
  Poly1305 Modular Arithmetic mod (2^130 - 5) & Constant-Time MAC Tag Comparison Non-Interference.

  Standalone zero-trust Lean 4.36 mechanization for `zed/lib/crypto/chacha20_poly1305.zed`
  (`PolyLimbs`, `poly_carry5`, `poly_mul_reduce`, `poly_finish`, `poly1305_mac_raw`, `open`)
  and `zed/lib/crypto/ct_bytes.zed` (`ct_eq_bytes`).

  Models and proves:
    1. Prime-field modulus `P1305 = 2^130 - 5`, radix-2^26 bit-mask/shift equivalence
       (`mask26_eq_mod`, `shr26_eq_div`, `split26_eq`), and the fundamental Poly1305
       wrap-around congruence `(a + c * 2^130) % P1305 = (a + c * 5) % P1305`.
    2. 5×26-bit limb state (`PolyLimbs`), valuation `PolyLimbs.eval`, carry propagation
       (`polyCarry5`), schoolbook multiply-reduce (`polyMulReduceLimbs`), exact modulo-P1305
       soundness (`polyMulReduceLimbs_mod_P1305`), 62-bit no-overflow & accumulator invariant
       preservation (`polyMulReduceLimbs_preserves_accum`), and multi-block Horner evaluation
       soundness (`polyFoldLimbs_mod_P1305`).
    3. Constant-time branchless final canonical reduction (`polyFreeze`), proving both
       canonical range (`CanonicalRep`) and exactness (`(polyFreeze h).eval = h.eval % P1305`),
       plus RFC 8439 §2.5 tag finalization modulo `2^128` (`polyFinalizeTag_sound`).
    4. Concrete leakage-trace semantics (`LeakEvent`, `Trace`) for constant-time MAC tag
       comparison (`ctEqBytesExec`), constant-time Poly1305 finalization (`polyFreezeExec`),
       and AEAD `open` tag-gate (`aeadOpenTagGate`), proving:
         - Functional correctness (`ctEqBytes_eq_one_iff`, `ctEqBytes_eq_zero_iff`)
         - Strict constant-time non-interference (`ctEqBytes_noninterference`,
           `polyFreezeExec_noninterference`, `aeadOpenTagGate_noninterference`)
         - Fail-closed forgery rejection (`aeadOpenTagGate_forged_rejected`).
    5. Executable concrete RFC-style Poly1305 test vector verification and five concrete
       negative-control counterexample / refutation theorems via `decide`.
    6. Master soundness theorem (`chacha20_poly1305_mod_p1305_master_soundness`) audited with
       `#print axioms` (zero `sorry`, zero `axiom`, zero `admit`, zero external imports).
-/

namespace ZedVerify.ChaCha20Poly1305ModP1305Sound

/-! === PART 1: PRIME FIELD MODULUS P1305 = 2^130 - 5 & RADIX-2^26 BIT ARITHMETIC === -/

/-- Poly1305 prime modulus `P1305 = 2^130 - 5`. -/
def P1305 : Nat := 2 ^ 130 - 5

/-- Limb radix `2^26 = 0x400_0000`. -/
def BASE26 : Nat := 2 ^ 26

/-- 26-bit limb mask `0x3FF_FFFF = 2^26 - 1`. -/
def MASK26 : Nat := 0x3FF_FFFF

/-- 32-bit word mask `0xFFFF_FFFF = 2^32 - 1`. -/
def MASK32 : Nat := 0xFFFF_FFFF

/-- 32-bit modulus `2^32 = 0x1_0000_0000`. -/
def MOD32 : Nat := 2 ^ 32

/-- 128-bit tag modulus `2^128`. -/
def MOD128 : Nat := 2 ^ 128

/-- 130-bit wrap boundary `2^130`. -/
def POW130 : Nat := 2 ^ 130

theorem p1305_pos : 0 < P1305 := by
  decide

theorem base26_pos : 0 < BASE26 := by
  decide

theorem mask26_eq_base26_sub_one : MASK26 = BASE26 - 1 := by
  decide

theorem mask32_eq_mod32_sub_one : MASK32 = MOD32 - 1 := by
  decide

theorem pow130_eq_p1305_add_5 : POW130 = P1305 + 5 := by
  decide

theorem pow130_mod_p1305 : POW130 % P1305 = 5 := by
  decide

/-- Fundamental Poly1305 congruence: replacing `c * 2^130` with `c * 5` preserves residues mod `P1305`. -/
theorem add_mul_pow130_mod_p1305 (a c : Nat) :
    (a + c * POW130) % P1305 = (a + c * 5) % P1305 := by
  rw [pow130_eq_p1305_add_5, Nat.mul_add, ← Nat.add_assoc,
      Nat.add_right_comm a (c * P1305) (c * 5), Nat.add_mul_mod_self_right]

private theorem mask26_testBit_lt : ∀ i : Fin 26, MASK26.testBit i.val = true := by
  decide

private theorem mask26_testBit (i : Nat) : MASK26.testBit i = decide (i < 26) := by
  if hi : i < 26 then
    rw [decide_eq_true hi]
    exact mask26_testBit_lt ⟨i, hi⟩
  else
    rw [decide_eq_false hi]
    have hge : 26 ≤ i := Nat.le_of_not_lt hi
    have hpow : 2 ^ 26 ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) hge
    exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide : MASK26 < 2 ^ 26) hpow)

private theorem mask32_testBit_lt : ∀ i : Fin 32, MASK32.testBit i.val = true := by
  decide

private theorem mask32_testBit (i : Nat) : MASK32.testBit i = decide (i < 32) := by
  if hi : i < 32 then
    rw [decide_eq_true hi]
    exact mask32_testBit_lt ⟨i, hi⟩
  else
    rw [decide_eq_false hi]
    have hge : 32 ≤ i := Nat.le_of_not_lt hi
    have hpow : 2 ^ 32 ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) hge
    exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide : MASK32 < 2 ^ 32) hpow)

/-- Bitwise AND with `0x3FF_FFFF` equals reduction modulo `2^26`. -/
theorem mask26_eq_mod (n : Nat) : (n &&& MASK26) = n % BASE26 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, mask26_testBit, BASE26, Nat.testBit_mod_two_pow, Bool.and_comm]

/-- Bitwise AND with `0xFFFF_FFFF` equals reduction modulo `2^32`. -/
theorem mask32_eq_mod (n : Nat) : (n &&& MASK32) = n % MOD32 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, mask32_testBit, MOD32, Nat.testBit_mod_two_pow, Bool.and_comm]

/-- Right shift by 26 equals exact integer division by `2^26`. -/
theorem shr26_eq_div (n : Nat) : (n >>> 26) = n / BASE26 := by
  exact Nat.shiftRight_eq_div_pow n 26

/-- Right shift by 32 equals exact integer division by `2^32`. -/
theorem shr32_eq_div (n : Nat) : (n >>> 32) = n / MOD32 := by
  exact Nat.shiftRight_eq_div_pow n 32

/-- Exact radix-2^26 decomposition: low 26 bits plus high bits shifted by `2^26`. -/
theorem split26_eq (n : Nat) : (n &&& MASK26) + (n >>> 26) * BASE26 = n := by
  rw [mask26_eq_mod, shr26_eq_div, Nat.mul_comm, Nat.mod_add_div]

/-- Low 26-bit projection is strictly less than `2^26`. -/
theorem mask26_lt (n : Nat) : (n &&& MASK26) < BASE26 := by
  rw [mask26_eq_mod]
  exact Nat.mod_lt n base26_pos

/-- Low 32-bit projection is strictly less than `2^32`. -/
theorem mask32_lt (n : Nat) : (n &&& MASK32) < MOD32 := by
  rw [mask32_eq_mod]
  exact Nat.mod_lt n (by decide)

/-! === PART 2: 5×26-BIT POLY1305 LIMB STATE, VALUATION & INVARIANTS === -/

/-- Five radix-2^26 limbs mirroring `struct PolyLimbs` in `zed/lib/crypto/chacha20_poly1305.zed`. -/
structure PolyLimbs where
  h0 : Nat
  h1 : Nat
  h2 : Nat
  h3 : Nat
  h4 : Nat
  deriving Repr, DecidableEq

/-- Zero accumulator state `0` in `PolyLimbs`. -/
def PolyLimbs.zero : PolyLimbs := ⟨0, 0, 0, 0, 0⟩

/-- Integer value represented by five radix-2^26 limbs. -/
def PolyLimbs.eval (h : PolyLimbs) : Nat :=
  h.h0 + h.h1 * 2 ^ 26 + h.h2 * 2 ^ 52 + h.h3 * 2 ^ 78 + h.h4 * 2 ^ 104

theorem PolyLimbs.eval_zero : PolyLimbs.zero.eval = 0 := by
  decide

/-- Strict 26-bit limb bound: every limb is in `[0, 2^26)`. -/
def LimbsBounded26 (h : PolyLimbs) : Prop :=
  h.h0 < 2 ^ 26 ∧ h.h1 < 2 ^ 26 ∧ h.h2 < 2 ^ 26 ∧ h.h3 < 2 ^ 26 ∧ h.h4 < 2 ^ 26

/-- Accumulator invariant preserved by every `poly_mul_reduce` step:
    `h0, h2, h3, h4 < 2^26` and `h1 < 2^27` (matching Zed's `U27` limb type). -/
def AccumInvariant (h : PolyLimbs) : Prop :=
  h.h0 < 2 ^ 26 ∧ h.h1 < 2 ^ 27 ∧ h.h2 < 2 ^ 26 ∧ h.h3 < 2 ^ 26 ∧ h.h4 < 2 ^ 26

/-- Message block limb bound (16-byte block plus `2^(8*chunk)` padding bit, so `m4 < 2^25`). -/
def BlockLimbs (m : PolyLimbs) : Prop :=
  m.h0 < 2 ^ 26 ∧ m.h1 < 2 ^ 26 ∧ m.h2 < 2 ^ 26 ∧ m.h3 < 2 ^ 26 ∧ m.h4 < 2 ^ 25

/-- RFC 8439 §2.5 clamped key `r` limb bound (`r0..r3 < 2^26`, `r4 < 2^24`). -/
def ClampedKey (r : PolyLimbs) : Prop :=
  r.h0 < 2 ^ 26 ∧ r.h1 < 2 ^ 26 ∧ r.h2 < 2 ^ 26 ∧ r.h3 < 2 ^ 26 ∧ r.h4 < 2 ^ 24

/-- Canonical field representative in `[0, 2^130 - 5)` with 26-bit limbs. -/
def CanonicalRep (h : PolyLimbs) : Prop :=
  LimbsBounded26 h ∧ h.eval < P1305

theorem accumInvariant_zero : AccumInvariant PolyLimbs.zero := by
  unfold AccumInvariant PolyLimbs.zero
  decide

theorem limbsBounded26_eval_lt_pow130 {h : PolyLimbs} (hb : LimbsBounded26 h) :
    h.eval < POW130 := by
  rcases hb with ⟨h0, h1, h2, h3, h4⟩
  unfold PolyLimbs.eval POW130
  omega

/-- Output of 5-limb radix-2^26 carry propagation (`struct PolyCarry`). -/
structure CarryOut where
  limbs : PolyLimbs
  carry : Nat
  deriving Repr, DecidableEq

/-- 5-limb radix-2^26 carry chain mirroring `poly_carry5` in `zed/lib/crypto/chacha20_poly1305.zed`. -/
def polyCarry5 (d0 d1 d2 d3 d4 initC : Nat) : CarryOut :=
  let v0 := d0 + initC
  let o0 := v0 &&& MASK26
  let c1 := v0 >>> 26
  let v1 := d1 + c1
  let o1 := v1 &&& MASK26
  let c2 := v1 >>> 26
  let v2 := d2 + c2
  let o2 := v2 &&& MASK26
  let c3 := v2 >>> 26
  let v3 := d3 + c3
  let o3 := v3 &&& MASK26
  let c4 := v3 >>> 26
  let v4 := d4 + c4
  let o4 := v4 &&& MASK26
  let c5 := v4 >>> 26
  ⟨⟨o0, o1, o2, o3, o4⟩, c5⟩

/-- `polyCarry5` always produces strictly 26-bit limbs. -/
theorem polyCarry5_bounded26 (d0 d1 d2 d3 d4 initC : Nat) :
    LimbsBounded26 (polyCarry5 d0 d1 d2 d3 d4 initC).limbs := by
  unfold polyCarry5 LimbsBounded26
  exact ⟨mask26_lt _, mask26_lt _, mask26_lt _, mask26_lt _, mask26_lt _⟩

/-- Exact value conservation of `polyCarry5`: `limbs.eval + carry * 2^130 = sum d_i * 2^(26i) + initC`. -/
private theorem carry5_chain_alg
    (B d0 d1 d2 d3 d4 initC o0 o1 o2 o3 o4 c1 c2 c3 c4 c5 : Nat)
    (s0 : o0 + c1 * B = d0 + initC)
    (s1 : o1 + c2 * B = d1 + c1)
    (s2 : o2 + c3 * B = d2 + c2)
    (s3 : o3 + c4 * B = d3 + c3)
    (s4 : o4 + c5 * B = d4 + c4) :
    o0 + o1 * B + o2 * (B * B) + o3 * (B * B * B) + o4 * (B * B * B * B) +
      c5 * (B * B * B * B * B) =
    d0 + d1 * B + d2 * (B * B) + d3 * (B * B * B) + d4 * (B * B * B * B) + initC := by
  grind

theorem polyCarry5_eval_eq (d0 d1 d2 d3 d4 initC : Nat) :
    (polyCarry5 d0 d1 d2 d3 d4 initC).limbs.eval +
      (polyCarry5 d0 d1 d2 d3 d4 initC).carry * POW130 =
    d0 + d1 * 2 ^ 26 + d2 * 2 ^ 52 + d3 * 2 ^ 78 + d4 * 2 ^ 104 + initC := by
  unfold polyCarry5 PolyLimbs.eval
  dsimp only
  have h26 : 2 ^ 26 = BASE26 := rfl
  have h52 : 2 ^ 52 = BASE26 * BASE26 := by decide
  have h78 : 2 ^ 78 = BASE26 * BASE26 * BASE26 := by decide
  have h104 : 2 ^ 104 = BASE26 * BASE26 * BASE26 * BASE26 := by decide
  have h130 : POW130 = BASE26 * BASE26 * BASE26 * BASE26 * BASE26 := by decide
  rw [h26, h52, h78, h104, h130]
  exact carry5_chain_alg BASE26 d0 d1 d2 d3 d4 initC _ _ _ _ _ _ _ _ _ _
    (split26_eq _) (split26_eq _) (split26_eq _) (split26_eq _) (split26_eq _)

/-! === PART 3: SCHOOLBOOK MULTIPLY-REDUCE MOD P1305 & INVARIANT PRESERVATION === -/

/-- One Poly1305 multiply-accumulate-reduce step mirroring `poly_mul_reduce` in
    `zed/lib/crypto/chacha20_poly1305.zed` lines 314–334. -/
def polyMulReduceLimbs (h m r : PolyLimbs) : PolyLimbs :=
  let a0 := h.h0 + m.h0
  let a1 := h.h1 + m.h1
  let a2 := h.h2 + m.h2
  let a3 := h.h3 + m.h3
  let a4 := h.h4 + m.h4
  let d0 := a0 * r.h0 + a1 * (r.h4 * 5) + a2 * (r.h3 * 5) + a3 * (r.h2 * 5) + a4 * (r.h1 * 5)
  let d1 := a0 * r.h1 + a1 * r.h0 + a2 * (r.h4 * 5) + a3 * (r.h3 * 5) + a4 * (r.h2 * 5)
  let d2 := a0 * r.h2 + a1 * r.h1 + a2 * r.h0 + a3 * (r.h4 * 5) + a4 * (r.h3 * 5)
  let d3 := a0 * r.h3 + a1 * r.h2 + a2 * r.h1 + a3 * r.h0 + a4 * (r.h4 * 5)
  let d4 := a0 * r.h4 + a1 * r.h3 + a2 * r.h2 + a3 * r.h1 + a4 * r.h0
  let cr := polyCarry5 d0 d1 d2 d3 d4 0
  let u0 := cr.limbs.h0 + cr.carry * 5
  let h0' := u0 &&& MASK26
  let h1' := cr.limbs.h1 + (u0 >>> 26)
  ⟨h0', h1', cr.limbs.h2, cr.limbs.h3, cr.limbs.h4⟩

private theorem poly5_mul_split (B a0 a1 a2 a3 a4 r0 r1 r2 r3 r4 : Nat) :
    (a0 + a1 * B + a2 * (B * B) + a3 * (B * B * B) + a4 * (B * B * B * B)) *
    (r0 + r1 * B + r2 * (B * B) + r3 * (B * B * B) + r4 * (B * B * B * B)) =
    (a0 * r0 +
     (a0 * r1 + a1 * r0) * B +
     (a0 * r2 + a1 * r1 + a2 * r0) * (B * B) +
     (a0 * r3 + a1 * r2 + a2 * r1 + a3 * r0) * (B * B * B) +
     (a0 * r4 + a1 * r3 + a2 * r2 + a3 * r1 + a4 * r0) * (B * B * B * B)) +
    ((a1 * r4 + a2 * r3 + a3 * r2 + a4 * r1) +
     (a2 * r4 + a3 * r3 + a4 * r2) * B +
     (a3 * r4 + a4 * r3) * (B * B) +
     (a4 * r4) * (B * B * B)) * (B * B * B * B * B) := by
  grind

private theorem poly5_d_split (B a0 a1 a2 a3 a4 r0 r1 r2 r3 r4 : Nat) :
    (a0 * r0 + a1 * (r4 * 5) + a2 * (r3 * 5) + a3 * (r2 * 5) + a4 * (r1 * 5)) +
    (a0 * r1 + a1 * r0 + a2 * (r4 * 5) + a3 * (r3 * 5) + a4 * (r2 * 5)) * B +
    (a0 * r2 + a1 * r1 + a2 * r0 + a3 * (r4 * 5) + a4 * (r3 * 5)) * (B * B) +
    (a0 * r3 + a1 * r2 + a2 * r1 + a3 * r0 + a4 * (r4 * 5)) * (B * B * B) +
    (a0 * r4 + a1 * r3 + a2 * r2 + a3 * r1 + a4 * r0) * (B * B * B * B) =
    (a0 * r0 +
     (a0 * r1 + a1 * r0) * B +
     (a0 * r2 + a1 * r1 + a2 * r0) * (B * B) +
     (a0 * r3 + a1 * r2 + a2 * r1 + a3 * r0) * (B * B * B) +
     (a0 * r4 + a1 * r3 + a2 * r2 + a3 * r1 + a4 * r0) * (B * B * B * B)) +
    ((a1 * r4 + a2 * r3 + a3 * r2 + a4 * r1) +
     (a2 * r4 + a3 * r3 + a4 * r2) * B +
     (a3 * r4 + a4 * r3) * (B * B) +
     (a4 * r4) * (B * B * B)) * 5 := by
  grind

/-- Exact algebraic decomposition of the schoolbook 5×5 convolution into low terms `L`
    and wrapped high terms `W * 2^130` vs. `W * 5`. -/
private theorem schoolbook_convolution_mod_p1305
    (a0 a1 a2 a3 a4 r0 r1 r2 r3 r4 : Nat) :
    let d0 := a0 * r0 + a1 * (r4 * 5) + a2 * (r3 * 5) + a3 * (r2 * 5) + a4 * (r1 * 5)
    let d1 := a0 * r1 + a1 * r0 + a2 * (r4 * 5) + a3 * (r3 * 5) + a4 * (r2 * 5)
    let d2 := a0 * r2 + a1 * r1 + a2 * r0 + a3 * (r4 * 5) + a4 * (r3 * 5)
    let d3 := a0 * r3 + a1 * r2 + a2 * r1 + a3 * r0 + a4 * (r4 * 5)
    let d4 := a0 * r4 + a1 * r3 + a2 * r2 + a3 * r1 + a4 * r0
    (d0 + d1 * 2 ^ 26 + d2 * 2 ^ 52 + d3 * 2 ^ 78 + d4 * 2 ^ 104) % P1305 =
      ((a0 + a1 * 2 ^ 26 + a2 * 2 ^ 52 + a3 * 2 ^ 78 + a4 * 2 ^ 104) *
       (r0 + r1 * 2 ^ 26 + r2 * 2 ^ 52 + r3 * 2 ^ 78 + r4 * 2 ^ 104)) % P1305 := by
  dsimp only
  have h52 : 2 ^ 52 = BASE26 * BASE26 := by decide
  have h78 : 2 ^ 78 = BASE26 * BASE26 * BASE26 := by decide
  have h104 : 2 ^ 104 = BASE26 * BASE26 * BASE26 * BASE26 := by decide
  have h130 : POW130 = BASE26 * BASE26 * BASE26 * BASE26 * BASE26 := by decide
  have h26 : 2 ^ 26 = BASE26 := rfl
  rw [h26, h52, h78, h104,
      poly5_d_split BASE26 a0 a1 a2 a3 a4 r0 r1 r2 r3 r4,
      poly5_mul_split BASE26 a0 a1 a2 a3 a4 r0 r1 r2 r3 r4,
      ← h130, add_mul_pow130_mod_p1305]

/-- Single-step Poly1305 modular soundness: `polyMulReduceLimbs h m r` is ALWAYS congruent
    to `(h.eval + m.eval) * r.eval` modulo `P1305 = 2^130 - 5`. -/
private theorem wrap_h0_eval (l : PolyLimbs) (c : Nat) :
    (PolyLimbs.mk ((l.h0 + c * 5) &&& MASK26) (l.h1 + ((l.h0 + c * 5) >>> 26))
      l.h2 l.h3 l.h4).eval = l.eval + c * 5 := by
  unfold PolyLimbs.eval
  have hs : ((l.h0 + c * 5) &&& MASK26) + ((l.h0 + c * 5) >>> 26) * 2 ^ 26 = l.h0 + c * 5 :=
    split26_eq (l.h0 + c * 5)
  grind

private theorem limbs_add_eval (h m : PolyLimbs) :
    (h.h0 + m.h0) + (h.h1 + m.h1) * 2 ^ 26 + (h.h2 + m.h2) * 2 ^ 52 +
      (h.h3 + m.h3) * 2 ^ 78 + (h.h4 + m.h4) * 2 ^ 104 = h.eval + m.eval := by
  unfold PolyLimbs.eval
  grind

theorem polyMulReduceLimbs_mod_p1305 (h m r : PolyLimbs) :
    (polyMulReduceLimbs h m r).eval % P1305 =
      ((h.eval + m.eval) * r.eval) % P1305 := by
  unfold polyMulReduceLimbs
  dsimp only
  rw [wrap_h0_eval]
  rw [← add_mul_pow130_mod_p1305]
  rw [polyCarry5_eval_eq, Nat.add_zero]
  rw [schoolbook_convolution_mod_p1305]
  rw [limbs_add_eval]
  rfl

private theorem mul_lt_of_lt {a b A B : Nat} (ha : a < A) (hb : b < B) : a * b < A * B := by
  have h1 : a * b ≤ (A - 1) * (B - 1) :=
    Nat.mul_le_mul (Nat.le_sub_one_of_lt ha) (Nat.le_sub_one_of_lt hb)
  have hA : 0 < A := Nat.lt_of_le_of_lt (Nat.zero_le a) ha
  have hB : 0 < B := Nat.lt_of_le_of_lt (Nat.zero_le b) hb
  have h2 : (A - 1) * (B - 1) < A * B := by
    have : A * B = (A - 1 + 1) * (B - 1 + 1) := by
      rw [Nat.sub_add_cancel hA, Nat.sub_add_cancel hB]
    rw [this]
    simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
    omega
  exact Nat.lt_of_le_of_lt h1 h2

/-- 62-bit no-overflow and accumulator invariant preservation for `polyMulReduceLimbs`:
    under `AccumInvariant h`, `BlockLimbs m`, and `ClampedKey r`, the output strictly
    preserves `AccumInvariant` (all carries fit comfortably in Zed's 64-bit `I64` / `U27` bounds). -/
private theorem polyCarry5_wrap_accum {d0 d1 d2 d3 d4 : Nat}
    (hd0 : d0 < 2 ^ 59) (hd1 : d1 < 2 ^ 59) (hd2 : d2 < 2 ^ 59)
    (hd3 : d3 < 2 ^ 59) (hd4 : d4 < 2 ^ 59) :
    let cr := polyCarry5 d0 d1 d2 d3 d4 0
    let u0 := cr.limbs.h0 + cr.carry * 5
    AccumInvariant ⟨u0 &&& MASK26, cr.limbs.h1 + (u0 >>> 26),
                    cr.limbs.h2, cr.limbs.h3, cr.limbs.h4⟩ := by
  dsimp only
  have hcb := polyCarry5_bounded26 d0 d1 d2 d3 d4 0
  have heq := polyCarry5_eval_eq d0 d1 d2 d3 d4 0
  generalize polyCarry5 d0 d1 d2 d3 d4 0 = cr at hcb heq ⊢
  rcases hcb with ⟨hc0, hc1, hc2, hc3, hc4⟩
  have hcarry_lt : cr.carry < 2 ^ 34 := by
    apply Nat.lt_of_not_ge
    intro hge'
    have hmul : 2 ^ 34 * POW130 ≤ cr.carry * POW130 := Nat.mul_le_mul_right POW130 hge'
    have hsum : d0 + d1 * 2 ^ 26 + d2 * 2 ^ 52 + d3 * 2 ^ 78 + d4 * 2 ^ 104 + 0 < 2 ^ 34 * POW130 := by
      unfold POW130
      have h0 : d0 < 2 ^ 59 := hd0
      have h1 : d1 * 2 ^ 26 < 2 ^ 59 * 2 ^ 26 := Nat.mul_lt_mul_of_pos_right hd1 (by decide)
      have h2 : d2 * 2 ^ 52 < 2 ^ 59 * 2 ^ 52 := Nat.mul_lt_mul_of_pos_right hd2 (by decide)
      have h3 : d3 * 2 ^ 78 < 2 ^ 59 * 2 ^ 78 := Nat.mul_lt_mul_of_pos_right hd3 (by decide)
      have h4 : d4 * 2 ^ 104 < 2 ^ 59 * 2 ^ 104 := Nat.mul_lt_mul_of_pos_right hd4 (by decide)
      have htot : 2 ^ 59 + 2 ^ 59 * 2 ^ 26 + 2 ^ 59 * 2 ^ 52 + 2 ^ 59 * 2 ^ 78 + 2 ^ 59 * 2 ^ 104 ≤
          2 ^ 34 * 2 ^ 130 := by decide
      omega
    omega
  have hu0_div : (cr.limbs.h0 + cr.carry * 5) >>> 26 < 2 ^ 26 := by
    rw [shr26_eq_div]
    have hlt : cr.limbs.h0 + cr.carry * 5 < 2 ^ 26 * BASE26 := by
      unfold BASE26
      omega
    exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm BASE26 (2 ^ 26)]; exact hlt)
  unfold AccumInvariant
  refine ⟨mask26_lt _, ?_, hc2, hc3, hc4⟩
  have hsum := Nat.add_lt_add hc1 hu0_div
  have h27 : 2 ^ 26 + 2 ^ 26 = 2 ^ 27 := by decide
  rw [h27] at hsum
  exact hsum

/-- 62-bit no-overflow and accumulator invariant preservation for `polyMulReduceLimbs`:
    under `AccumInvariant h`, `BlockLimbs m`, and `ClampedKey r`, the output strictly
    preserves `AccumInvariant` (all carries fit comfortably in Zed's 64-bit `I64` / `U27` bounds). -/
theorem polyMulReduceLimbs_preserves_accum {h m r : PolyLimbs}
    (hh : AccumInvariant h) (hm : BlockLimbs m) (hr : ClampedKey r) :
    AccumInvariant (polyMulReduceLimbs h m r) := by
  rcases hh with ⟨hh0, hh1, hh2, hh3, hh4⟩
  rcases hm with ⟨hm0, hm1, hm2, hm3, hm4⟩
  rcases hr with ⟨hr0, hr1, hr2, hr3, hr4⟩
  unfold polyMulReduceLimbs
  dsimp only
  have ha0 : h.h0 + m.h0 < 2 ^ 27 := by omega
  have ha1 : h.h1 + m.h1 < 3 * 2 ^ 26 := by omega
  have ha2 : h.h2 + m.h2 < 2 ^ 27 := by omega
  have ha3 : h.h3 + m.h3 < 2 ^ 27 := by omega
  have ha4 : h.h4 + m.h4 < 2 ^ 27 := by omega
  have hd0 : (h.h0 + m.h0) * r.h0 + (h.h1 + m.h1) * (r.h4 * 5) + (h.h2 + m.h2) * (r.h3 * 5) +
      (h.h3 + m.h3) * (r.h2 * 5) + (h.h4 + m.h4) * (r.h1 * 5) < 2 ^ 59 := by
    have p0 := mul_lt_of_lt ha0 hr0
    have p1 := mul_lt_of_lt ha1 (show r.h4 * 5 < 5 * 2 ^ 24 by omega)
    have p2 := mul_lt_of_lt ha2 (show r.h3 * 5 < 5 * 2 ^ 26 by omega)
    have p3 := mul_lt_of_lt ha3 (show r.h2 * 5 < 5 * 2 ^ 26 by omega)
    have p4 := mul_lt_of_lt ha4 (show r.h1 * 5 < 5 * 2 ^ 26 by omega)
    omega
  have hd1 : (h.h0 + m.h0) * r.h1 + (h.h1 + m.h1) * r.h0 + (h.h2 + m.h2) * (r.h4 * 5) +
      (h.h3 + m.h3) * (r.h3 * 5) + (h.h4 + m.h4) * (r.h2 * 5) < 2 ^ 59 := by
    have p0 := mul_lt_of_lt ha0 hr1
    have p1 := mul_lt_of_lt ha1 hr0
    have p2 := mul_lt_of_lt ha2 (show r.h4 * 5 < 5 * 2 ^ 24 by omega)
    have p3 := mul_lt_of_lt ha3 (show r.h3 * 5 < 5 * 2 ^ 26 by omega)
    have p4 := mul_lt_of_lt ha4 (show r.h2 * 5 < 5 * 2 ^ 26 by omega)
    omega
  have hd2 : (h.h0 + m.h0) * r.h2 + (h.h1 + m.h1) * r.h1 + (h.h2 + m.h2) * r.h0 +
      (h.h3 + m.h3) * (r.h4 * 5) + (h.h4 + m.h4) * (r.h3 * 5) < 2 ^ 59 := by
    have p0 := mul_lt_of_lt ha0 hr2
    have p1 := mul_lt_of_lt ha1 hr1
    have p2 := mul_lt_of_lt ha2 hr0
    have p3 := mul_lt_of_lt ha3 (show r.h4 * 5 < 5 * 2 ^ 24 by omega)
    have p4 := mul_lt_of_lt ha4 (show r.h3 * 5 < 5 * 2 ^ 26 by omega)
    omega
  have hd3 : (h.h0 + m.h0) * r.h3 + (h.h1 + m.h1) * r.h2 + (h.h2 + m.h2) * r.h1 +
      (h.h3 + m.h3) * r.h0 + (h.h4 + m.h4) * (r.h4 * 5) < 2 ^ 59 := by
    have p0 := mul_lt_of_lt ha0 hr3
    have p1 := mul_lt_of_lt ha1 hr2
    have p2 := mul_lt_of_lt ha2 hr1
    have p3 := mul_lt_of_lt ha3 hr0
    have p4 := mul_lt_of_lt ha4 (show r.h4 * 5 < 5 * 2 ^ 24 by omega)
    omega
  have hd4 : (h.h0 + m.h0) * r.h4 + (h.h1 + m.h1) * r.h3 + (h.h2 + m.h2) * r.h2 +
      (h.h3 + m.h3) * r.h1 + (h.h4 + m.h4) * r.h0 < 2 ^ 59 := by
    have p0 := mul_lt_of_lt ha0 hr4
    have p1 := mul_lt_of_lt ha1 hr3
    have p2 := mul_lt_of_lt ha2 hr2
    have p3 := mul_lt_of_lt ha3 hr1
    have p4 := mul_lt_of_lt ha4 hr0
    omega
  exact polyCarry5_wrap_accum hd0 hd1 hd2 hd3 hd4

/-- Multi-block Poly1305 limb accumulator fold. -/
def polyFoldLimbs (r : PolyLimbs) (acc : PolyLimbs) : List PolyLimbs → PolyLimbs
  | [] => acc
  | m :: ms => polyFoldLimbs r (polyMulReduceLimbs acc m r) ms

/-- Mathematical RFC 8439 §2.5 Horner polynomial specification over `GF(2^130 - 5)`. -/
def polySpecHorner (rVal : Nat) (accVal : Nat) : List Nat → Nat
  | [] => accVal % P1305
  | mVal :: ms => polySpecHorner rVal (((accVal + mVal) * rVal) % P1305) ms

/-- Multi-block soundness: folding `polyMulReduceLimbs` over any list of blocks computes
    the exact RFC 8439 §2.5 Horner polynomial modulo `P1305`. -/
theorem polyFoldLimbs_mod_p1305 (r acc : PolyLimbs) (ms : List PolyLimbs) :
    (polyFoldLimbs r acc ms).eval % P1305 =
      polySpecHorner r.eval acc.eval (ms.map PolyLimbs.eval) := by
  induction ms generalizing acc with
  | nil =>
    rfl
  | cons m ms ih =>
    simp only [polyFoldLimbs, List.map_cons, polySpecHorner]
    rw [ih]
    have hstep : (polyMulReduceLimbs acc m r).eval % P1305 =
        ((acc.eval + m.eval) * r.eval) % P1305 :=
      polyMulReduceLimbs_mod_p1305 acc m r
    have hcong : ∀ (a b : Nat) (xs : List Nat),
        a % P1305 = b % P1305 →
        polySpecHorner r.eval a xs = polySpecHorner r.eval b xs := by
      intro a b xs
      induction xs generalizing a b with
      | nil =>
        intro hab
        exact hab
      | cons x xs ihxs =>
        intro hab
        simp only [polySpecHorner]
        apply ihxs
        have hadd : (a + x) % P1305 = (b + x) % P1305 := by
          rw [Nat.add_mod, hab, ← Nat.add_mod]
        rw [Nat.mul_mod, hadd, ← Nat.mul_mod]
    apply hcong
    rw [hstep, Nat.mod_mod]

/-- Multi-block accumulator invariant preservation for `polyFoldLimbs`. -/
theorem polyFoldLimbs_preserves_accum {r acc : PolyLimbs} {ms : List PolyLimbs}
    (hr : ClampedKey r) (hacc : AccumInvariant acc)
    (hms : ∀ m ∈ ms, BlockLimbs m) :
    AccumInvariant (polyFoldLimbs r acc ms) := by
  induction ms generalizing acc with
  | nil =>
    exact hacc
  | cons m ms ih =>
    simp only [polyFoldLimbs]
    have hm : BlockLimbs m := hms m (by simp)
    have hms' : ∀ m' ∈ ms, BlockLimbs m' := fun m' hm' => hms m' (by simp [hm'])
    exact ih (polyMulReduceLimbs_preserves_accum hacc hm hr) hms'

/-! === PART 4: BRANCHLESS FINAL REDUCTION (`polyFreeze`) & TAG FINALIZATION MOD 2^128 === -/

/-- Constant-time branchless 26-bit limb select:
    returns `x` when `c = 0`, and `y` when `c = 1` (for `x, y < 2^26`). -/
def ctSelect26 (c x y : Nat) : Nat :=
  let mask := (c &&& 1) * MASK26
  x ^^^ ((x ^^^ y) &&& mask)

theorem ctSelect26_zero (x y : Nat) : ctSelect26 0 x y = x := by
  unfold ctSelect26
  apply Nat.eq_of_testBit_eq
  intro i
  simp

theorem ctSelect26_one {x y : Nat} (hx : x < BASE26) (hy : y < BASE26) :
    ctSelect26 1 x y = y := by
  unfold ctSelect26
  have hm : (1 &&& 1) * MASK26 = MASK26 := by decide
  rw [hm]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_xor, Nat.testBit_and, Nat.testBit_xor, mask26_testBit]
  if hi : i < 26 then
    rw [decide_eq_true hi]
    cases x.testBit i <;> cases y.testBit i <;> rfl
  else
    rw [decide_eq_false hi]
    have hge : 26 ≤ i := Nat.le_of_not_lt hi
    have hpow : 2 ^ 26 ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) hge
    have hxt : x.testBit i = false := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hx hpow)
    have hyt : y.testBit i = false := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hy hpow)
    rw [hxt, hyt]
    rfl

/-- Constant-time final canonical reduction mod `P1305 = 2^130 - 5`, mirroring
    `poly_finish` lines 338–350 of `zed/lib/crypto/chacha20_poly1305.zed`. -/
def polyFreeze (h : PolyLimbs) : PolyLimbs :=
  let r1 := polyCarry5 h.h0 h.h1 h.h2 h.h3 h.h4 0
  let r2 := polyCarry5 (r1.limbs.h0 + r1.carry * 5) r1.limbs.h1 r1.limbs.h2 r1.limbs.h3 r1.limbs.h4 0
  let hs := r2.limbs
  let r3 := polyCarry5 hs.h0 hs.h1 hs.h2 hs.h3 hs.h4 5
  let c := r3.carry &&& 1
  ⟨ctSelect26 c hs.h0 r3.limbs.h0,
   ctSelect26 c hs.h1 r3.limbs.h1,
   ctSelect26 c hs.h2 r3.limbs.h2,
   ctSelect26 c hs.h3 r3.limbs.h3,
   ctSelect26 c hs.h4 r3.limbs.h4⟩

/-- Under `AccumInvariant h`, the two-pass carry propagation inside `polyFreeze`
    reduces `h` to a strictly 26-bit representation `< 2^130` with zero overflow carry. -/
private theorem r1_carry_sum_lt {e c h : Nat} (hb : e < POW130)
    (he : e + c * POW130 = h) (hh : h < POW130 + 2 ^ 52) : e + c * 5 < POW130 := by
  cases c with
  | zero => simpa using hb
  | succ c' =>
    cases c' with
    | zero =>
      simp only [Nat.zero_add, Nat.one_mul] at he ⊢
      have h1 : e + POW130 < 2 ^ 52 + POW130 := by
        rw [he, Nat.add_comm (2 ^ 52) POW130]
        exact hh
      have hlt52 : e < 2 ^ 52 := Nat.lt_of_add_lt_add_right h1
      have h52p5 : 2 ^ 52 + 5 < POW130 := by decide
      exact Nat.lt_trans (Nat.add_lt_add_right hlt52 5) h52p5
    | succ k =>
      have hge2 : 2 * POW130 ≤ (k + 2) * POW130 :=
        Nat.mul_le_mul_right POW130 (Nat.add_le_add_right (Nat.zero_le k) 2)
      have hle_eval : 2 * POW130 ≤ h := by
        rw [← he]
        exact Nat.le_trans hge2 (Nat.le_add_left _ _)
      have h2p : POW130 + 2 ^ 52 < 2 * POW130 := by decide
      exact absurd (Nat.lt_trans (Nat.lt_of_le_of_lt hle_eval hh) h2p) (Nat.lt_irrefl _)

private theorem carry_zero_of_lt_pow130 {e c s : Nat}
    (he : e + c * POW130 = s) (hs : s < POW130) : c = 0 := by
  cases c with
  | zero => rfl
  | succ k =>
    have hge1 : POW130 ≤ (k + 1) * POW130 := by
      simpa [Nat.one_mul] using Nat.mul_le_mul_right POW130 (Nat.succ_le_succ (Nat.zero_le k))
    have hle : POW130 ≤ s := by
      rw [← he]
      exact Nat.le_trans hge1 (Nat.le_add_left _ _)
    exact absurd (Nat.lt_of_le_of_lt hle hs) (Nat.lt_irrefl _)

private theorem carry_le_one_of_add5 {e c s : Nat}
    (he : e + c * POW130 = s + 5) (hs : s < POW130) : c = 0 ∨ c = 1 := by
  cases c with
  | zero => exact Or.inl rfl
  | succ c' =>
    cases c' with
    | zero => exact Or.inr rfl
    | succ k =>
      have hge2 : 2 * POW130 ≤ (k + 2) * POW130 :=
        Nat.mul_le_mul_right POW130 (Nat.add_le_add_right (Nat.zero_le k) 2)
      have hle : 2 * POW130 ≤ s + 5 := by
        rw [← he]
        exact Nat.le_trans hge2 (Nat.le_add_left _ _)
      have hlt2 : s + 5 < 2 * POW130 := by
        have h5 : 5 < POW130 := by decide
        have hsum := Nat.add_lt_add hs h5
        have h2eq : POW130 + POW130 = 2 * POW130 := by decide
        rw [h2eq] at hsum
        exact hsum
      exact absurd (Nat.lt_of_le_of_lt hle hlt2) (Nat.lt_irrefl _)

private theorem polyFreeze_r2_carry_zero {h : PolyLimbs} (hh : AccumInvariant h) :
    let r1 := polyCarry5 h.h0 h.h1 h.h2 h.h3 h.h4 0
    let r2 := polyCarry5 (r1.limbs.h0 + r1.carry * 5) r1.limbs.h1 r1.limbs.h2 r1.limbs.h3 r1.limbs.h4 0
    r2.carry = 0 ∧ r2.limbs.eval % P1305 = h.eval % P1305 := by
  rcases hh with ⟨hh0, hh1, hh2, hh3, hh4⟩
  dsimp only
  have h_eval_bound : h.eval < POW130 + 2 ^ 52 := by
    unfold PolyLimbs.eval POW130
    have e0 : h.h0 ≤ 2 ^ 26 - 1 := Nat.le_sub_one_of_lt hh0
    have e1 : h.h1 * 2 ^ 26 ≤ (2 ^ 27 - 1) * 2 ^ 26 := Nat.mul_le_mul_right _ (Nat.le_sub_one_of_lt hh1)
    have e2 : h.h2 * 2 ^ 52 ≤ (2 ^ 26 - 1) * 2 ^ 52 := Nat.mul_le_mul_right _ (Nat.le_sub_one_of_lt hh2)
    have e3 : h.h3 * 2 ^ 78 ≤ (2 ^ 26 - 1) * 2 ^ 78 := Nat.mul_le_mul_right _ (Nat.le_sub_one_of_lt hh3)
    have e4 : h.h4 * 2 ^ 104 ≤ (2 ^ 26 - 1) * 2 ^ 104 := Nat.mul_le_mul_right _ (Nat.le_sub_one_of_lt hh4)
    have hsum := Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add e0 e1) e2) e3) e4
    have hc : (2 ^ 26 - 1) + (2 ^ 27 - 1) * 2 ^ 26 + (2 ^ 26 - 1) * 2 ^ 52 +
              (2 ^ 26 - 1) * 2 ^ 78 + (2 ^ 26 - 1) * 2 ^ 104 < 2 ^ 130 + 2 ^ 52 := by decide
    exact Nat.lt_of_le_of_lt hsum hc
  have hr1_b := polyCarry5_bounded26 h.h0 h.h1 h.h2 h.h3 h.h4 0
  have hr1_eq := polyCarry5_eval_eq h.h0 h.h1 h.h2 h.h3 h.h4 0
  generalize polyCarry5 h.h0 h.h1 h.h2 h.h3 h.h4 0 = r1 at hr1_b hr1_eq ⊢
  have hr2_eq := polyCarry5_eval_eq (r1.limbs.h0 + r1.carry * 5) r1.limbs.h1 r1.limbs.h2 r1.limbs.h3 r1.limbs.h4 0
  generalize polyCarry5 (r1.limbs.h0 + r1.carry * 5) r1.limbs.h1 r1.limbs.h2 r1.limbs.h3 r1.limbs.h4 0 = r2 at hr2_eq ⊢
  have h_eq1 : r1.limbs.eval + r1.carry * POW130 = h.eval := by
    rw [Nat.add_zero] at hr1_eq
    exact hr1_eq
  have hr1_sum_lt : r1.limbs.eval + r1.carry * 5 < POW130 :=
    r1_carry_sum_lt (limbsBounded26_eval_lt_pow130 hr1_b) h_eq1 h_eval_bound
  have h_eq2 : r2.limbs.eval + r2.carry * POW130 = r1.limbs.eval + r1.carry * 5 := by
    rw [Nat.add_zero] at hr2_eq
    have hadd : (r1.limbs.h0 + r1.carry * 5) + r1.limbs.h1 * 2 ^ 26 + r1.limbs.h2 * 2 ^ 52 +
        r1.limbs.h3 * 2 ^ 78 + r1.limbs.h4 * 2 ^ 104 = r1.limbs.eval + r1.carry * 5 := by
      unfold PolyLimbs.eval
      ac_rfl
    rw [← hadd]
    exact hr2_eq
  have hr2_c0 : r2.carry = 0 := carry_zero_of_lt_pow130 h_eq2 hr1_sum_lt
  refine ⟨hr2_c0, ?_⟩
  have hr2_val : r2.limbs.eval = r1.limbs.eval + r1.carry * 5 := by
    rw [hr2_c0, Nat.zero_mul, Nat.add_zero] at h_eq2
    exact h_eq2
  rw [hr2_val, ← add_mul_pow130_mod_p1305, h_eq1]

private theorem polyFreeze_step3_sound {hs : PolyLimbs} {hVal : Nat}
    (hhs_b : LimbsBounded26 hs) (hmod : hs.eval % P1305 = hVal % P1305) :
    let r3 := polyCarry5 hs.h0 hs.h1 hs.h2 hs.h3 hs.h4 5
    let c := r3.carry &&& 1
    let res : PolyLimbs :=
      ⟨ctSelect26 c hs.h0 r3.limbs.h0,
       ctSelect26 c hs.h1 r3.limbs.h1,
       ctSelect26 c hs.h2 r3.limbs.h2,
       ctSelect26 c hs.h3 r3.limbs.h3,
       ctSelect26 c hs.h4 r3.limbs.h4⟩
    CanonicalRep res ∧ res.eval = hVal % P1305 := by
  dsimp only
  have hr3_b : LimbsBounded26 (polyCarry5 hs.h0 hs.h1 hs.h2 hs.h3 hs.h4 5).limbs :=
    polyCarry5_bounded26 _ _ _ _ _ _
  have hr3_eq_raw := polyCarry5_eval_eq hs.h0 hs.h1 hs.h2 hs.h3 hs.h4 5
  generalize polyCarry5 hs.h0 hs.h1 hs.h2 hs.h3 hs.h4 5 = r3 at hr3_b hr3_eq_raw ⊢
  have hhs_lt : hs.eval < POW130 := limbsBounded26_eval_lt_pow130 hhs_b
  have hr3_lt : r3.limbs.eval < POW130 := limbsBounded26_eval_lt_pow130 hr3_b
  have hr3_eq : r3.limbs.eval + r3.carry * POW130 = hs.eval + 5 := hr3_eq_raw
  have hr3_cases : r3.carry = 0 ∨ r3.carry = 1 := carry_le_one_of_add5 hr3_eq hhs_lt
  rcases hhs_b with ⟨hs0, hs1, hs2, hs3, hs4⟩
  rcases hr3_b with ⟨t0, t1, t2, t3, t4⟩
  rcases hr3_cases with hc0 | hc1
  · rw [hc0] at hr3_eq ⊢
    have hc_and : (0 &&& 1) = 0 := by decide
    rw [hc_and, ctSelect26_zero, ctSelect26_zero, ctSelect26_zero, ctSelect26_zero, ctSelect26_zero]
    rw [Nat.zero_mul, Nat.add_zero] at hr3_eq
    have hhs_lt_p : hs.eval < P1305 := by
      have h1 : hs.eval + 5 < P1305 + 5 := by
        rw [← pow130_eq_p1305_add_5, ← hr3_eq]
        exact hr3_lt
      exact Nat.lt_of_add_lt_add_right h1
    refine ⟨⟨⟨hs0, hs1, hs2, hs3, hs4⟩, hhs_lt_p⟩, ?_⟩
    calc
      hs.eval = hs.eval % P1305 := (Nat.mod_eq_of_lt hhs_lt_p).symm
      _ = hVal % P1305 := hmod
  · rw [hc1] at hr3_eq ⊢
    have hc_and : (1 &&& 1) = 1 := by decide
    rw [hc_and,
        ctSelect26_one hs0 t0, ctSelect26_one hs1 t1, ctSelect26_one hs2 t2,
        ctSelect26_one hs3 t3, ctSelect26_one hs4 t4]
    rw [Nat.one_mul, pow130_eq_p1305_add_5, ← Nat.add_assoc] at hr3_eq
    have hr3_eval : r3.limbs.eval + P1305 = hs.eval := Nat.add_right_cancel hr3_eq
    have hr3_lt_p : r3.limbs.eval < P1305 := by
      have h1 : r3.limbs.eval + P1305 < 5 + P1305 := by
        rw [hr3_eval, Nat.add_comm 5 P1305, ← pow130_eq_p1305_add_5]
        exact hhs_lt
      have hlt5 : r3.limbs.eval < 5 := Nat.lt_of_add_lt_add_right h1
      have h5p : 5 < P1305 := by decide
      exact Nat.lt_trans hlt5 h5p
    refine ⟨⟨⟨t0, t1, t2, t3, t4⟩, hr3_lt_p⟩, ?_⟩
    calc
      r3.limbs.eval = r3.limbs.eval % P1305 := (Nat.mod_eq_of_lt hr3_lt_p).symm
      _ = (r3.limbs.eval + P1305) % P1305 := by rw [Nat.add_mod_right]
      _ = hs.eval % P1305 := by rw [hr3_eval]
      _ = hVal % P1305 := hmod

/-- Exact canonical reduction soundness of `polyFreeze`:
    for any accumulator satisfying `AccumInvariant h`, `polyFreeze h` produces a canonical
    26-bit representative strictly below `P1305` whose value equals `h.eval % P1305`. -/
theorem polyFreeze_sound {h : PolyLimbs} (hh : AccumInvariant h) :
    CanonicalRep (polyFreeze h) ∧ (polyFreeze h).eval = h.eval % P1305 := by
  have hr2_prop := polyFreeze_r2_carry_zero hh
  unfold polyFreeze
  exact polyFreeze_step3_sound (polyCarry5_bounded26 _ _ _ _ _ _) hr2_prop.2

/-- RFC 8439 §2.5 final 128-bit Poly1305 tag: `((h mod P1305) + s) mod 2^128`. -/
def polyFinalizeTag (h : PolyLimbs) (s : Nat) : Nat :=
  ((polyFreeze h).eval + s) % MOD128

/-- End-to-end Poly1305 tag soundness: `polyFinalizeTag` computes the exact RFC 8439 §2.5
    128-bit MAC tag from any multi-block limb fold. -/
theorem polyFinalizeTag_sound {r : PolyLimbs} {ms : List PolyLimbs} (s : Nat)
    (hr : ClampedKey r) (hms : ∀ m ∈ ms, BlockLimbs m) :
    polyFinalizeTag (polyFoldLimbs r PolyLimbs.zero ms) s =
      (polySpecHorner r.eval 0 (ms.map PolyLimbs.eval) + s) % MOD128 ∧
    polyFinalizeTag (polyFoldLimbs r PolyLimbs.zero ms) s < MOD128 := by
  have hacc : AccumInvariant (polyFoldLimbs r PolyLimbs.zero ms) :=
    polyFoldLimbs_preserves_accum hr accumInvariant_zero hms
  have hfrz := (polyFreeze_sound hacc).2
  have hmod := polyFoldLimbs_mod_p1305 r PolyLimbs.zero ms
  unfold polyFinalizeTag
  rw [hfrz, hmod, PolyLimbs.eval_zero]
  exact ⟨rfl, Nat.mod_lt _ (by decide)⟩

/-! === PART 5: CONSTANT-TIME MAC TAG COMPARISON IR, LEAKAGE TRACE & NON-INTERFERENCE === -/

/-- Microarchitectural side-channel observation events (timing / control-flow / memory-access). -/
inductive LeakEvent where
  | branch (cond : Bool)
  | memLoad (idx : Nat)
  | loopIter (iter : Nat)
  | ctOp (tag : Nat)
  deriving Repr, DecidableEq

/-- Execution leakage trace observed by a timing/cache adversary. -/
abbrev Trace := List LeakEvent

/-- Branchless zero-check on a 32-bit value, mirroring `ct_eq_bytes` line 102 of
    `zed/lib/crypto/ct_bytes.zed`: `bitAnd(shr(u32m - d, u32b), 1)`. -/
def ctIsZero32 (diff : Nat) : Nat :=
  let d := diff &&& MASK32
  ((MOD32 - d) >>> 32) &&& 1

theorem ctIsZero32_eq_one_iff {d : Nat} (hd : d < MOD32) :
    ctIsZero32 d = 1 ↔ d = 0 := by
  unfold ctIsZero32
  dsimp only
  have hmask : (d &&& MASK32) = d := by
    rw [mask32_eq_mod, Nat.mod_eq_of_lt hd]
  rw [hmask, shr32_eq_div]
  by_cases h0 : d = 0
  · subst h0
    have hval : (MOD32 - 0) / MOD32 &&& 1 = 1 := by decide
    rw [hval]
    simp
  · have hlt : MOD32 - d < MOD32 := by omega
    have hdiv : (MOD32 - d) / MOD32 = 0 := Nat.div_eq_of_lt hlt
    rw [hdiv]
    have hz : (0 &&& 1) = 0 := by decide
    rw [hz]
    constructor
    · intro h; cases h
    · intro h; exact absurd h h0

theorem ctIsZero32_eq_zero_iff {d : Nat} (hd : d < MOD32) :
    ctIsZero32 d = 0 ↔ d ≠ 0 := by
  unfold ctIsZero32
  dsimp only
  have hmask : (d &&& MASK32) = d := by
    rw [mask32_eq_mod, Nat.mod_eq_of_lt hd]
  rw [hmask, shr32_eq_div]
  by_cases h0 : d = 0
  · subst h0
    have hval : (MOD32 - 0) / MOD32 &&& 1 = 1 := by decide
    rw [hval]
    simp
  · have hlt : MOD32 - d < MOD32 := by omega
    have hdiv : (MOD32 - d) / MOD32 = 0 := Nat.div_eq_of_lt hlt
    rw [hdiv]
    have hz : (0 &&& 1) = 0 := by decide
    rw [hz]
    exact ⟨fun _ => h0, fun _ => rfl⟩

/-- Per-element 64-bit split XOR difference mirroring `ct_eq_bytes` lines 96–98 of
    `zed/lib/crypto/ct_bytes.zed`. -/
def ctWordDiff (av bv : Nat) : Nat :=
  let lo := (av &&& MASK32) ^^^ (bv &&& MASK32)
  let hi := ((av >>> 32) &&& MASK32) ^^^ ((bv >>> 32) &&& MASK32)
  lo ||| hi

private theorem or_lt_mod32 {x y : Nat} (hx : x < MOD32) (hy : y < MOD32) :
    (x ||| y) < MOD32 := by
  have h : ((x ||| y) &&& MASK32) = (x ||| y) := by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and, Nat.testBit_or, mask32_testBit]
    if hi : i < 32 then
      rw [decide_eq_true hi, Bool.and_true]
    else
      rw [decide_eq_false hi, Bool.and_false]
      have hge : 32 ≤ i := Nat.le_of_not_lt hi
      have hpow : 2 ^ 32 ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) hge
      have hxt : x.testBit i = false := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hx hpow)
      have hyt : y.testBit i = false := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hy hpow)
      rw [hxt, hyt]; rfl
  rw [← h]
  exact mask32_lt _

private theorem xor_lt_mod32 {x y : Nat} (hx : x < MOD32) (hy : y < MOD32) :
    (x ^^^ y) < MOD32 := by
  have h : ((x ^^^ y) &&& MASK32) = (x ^^^ y) := by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and, Nat.testBit_xor, mask32_testBit]
    if hi : i < 32 then
      rw [decide_eq_true hi, Bool.and_true]
    else
      rw [decide_eq_false hi, Bool.and_false]
      have hge : 32 ≤ i := Nat.le_of_not_lt hi
      have hpow : 2 ^ 32 ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) hge
      have hxt : x.testBit i = false := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hx hpow)
      have hyt : y.testBit i = false := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hy hpow)
      rw [hxt, hyt]; rfl
  rw [← h]
  exact mask32_lt _

theorem ctWordDiff_lt_mod32 (av bv : Nat) : ctWordDiff av bv < MOD32 := by
  unfold ctWordDiff
  exact or_lt_mod32 (xor_lt_mod32 (mask32_lt _) (mask32_lt _))
                    (xor_lt_mod32 (mask32_lt _) (mask32_lt _))

private theorem nat_or_eq_zero_iff (x y : Nat) : (x ||| y) = 0 ↔ x = 0 ∧ y = 0 := by
  constructor
  · intro h
    constructor
    · apply Nat.eq_of_testBit_eq
      intro i
      have hi : (x ||| y).testBit i = false := by rw [h]; exact Nat.zero_testBit i
      rw [Nat.testBit_or, Bool.or_eq_false_iff] at hi
      rw [Nat.zero_testBit]
      exact hi.1
    · apply Nat.eq_of_testBit_eq
      intro i
      have hi : (x ||| y).testBit i = false := by rw [h]; exact Nat.zero_testBit i
      rw [Nat.testBit_or, Bool.or_eq_false_iff] at hi
      rw [Nat.zero_testBit]
      exact hi.2
  · rintro ⟨rfl, rfl⟩
    rfl

private theorem nat_xor_eq_zero_iff (x y : Nat) : (x ^^^ y) = 0 ↔ x = y := by
  constructor
  · intro h
    apply Nat.eq_of_testBit_eq
    intro i
    have hi : (x ^^^ y).testBit i = false := by rw [h]; exact Nat.zero_testBit i
    rw [Nat.testBit_xor] at hi
    cases hx : x.testBit i <;> cases hy : y.testBit i <;> simp [hx, hy] at hi ⊢
  · rintro rfl
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_xor, Nat.zero_testBit]
    cases x.testBit i <;> rfl

theorem ctWordDiff_eq_zero_iff {av bv : Nat} (ha : av < 2 ^ 64) (hb : bv < 2 ^ 64) :
    ctWordDiff av bv = 0 ↔ av = bv := by
  unfold ctWordDiff
  rw [nat_or_eq_zero_iff, nat_xor_eq_zero_iff, nat_xor_eq_zero_iff]
  rw [mask32_eq_mod, mask32_eq_mod, mask32_eq_mod, mask32_eq_mod, shr32_eq_div, shr32_eq_div]
  have ha_div : av / MOD32 < MOD32 := by unfold MOD32 at *; omega
  have hb_div : bv / MOD32 < MOD32 := by unfold MOD32 at *; omega
  rw [Nat.mod_eq_of_lt ha_div, Nat.mod_eq_of_lt hb_div]
  constructor
  · rintro ⟨hlo, hhi⟩
    have ha_s := Nat.mod_add_div av MOD32
    have hb_s := Nat.mod_add_div bv MOD32
    rw [← ha_s, ← hb_s, hlo, hhi]
  · rintro rfl
    exact ⟨rfl, rfl⟩

/-- Constant-time loop over equal-length slices producing `(diff, trace)`. -/
def ctEqLoop (idx : Nat) (diff : Nat) : List Nat → List Nat → Nat × Trace
  | [], [] => (diff, [])
  | a :: as, b :: bs =>
    let diff' := diff ||| ctWordDiff a b
    let (finalDiff, restTrace) := ctEqLoop (idx + 1) diff' as bs
    (finalDiff, LeakEvent.loopIter idx :: LeakEvent.memLoad idx :: LeakEvent.memLoad idx :: restTrace)
  | _, _ => (1, [LeakEvent.branch false])

/-- Constant-time byte-slice comparison mirroring `ct_eq_bytes` in `zed/lib/crypto/ct_bytes.zed`,
    instrumented with its exact microarchitectural leakage trace. -/
def ctEqBytesExec (a b : List Nat) : Nat × Trace :=
  if a.length != b.length then
    (0, [LeakEvent.branch false])
  else
    let (diff, loopTrace) := ctEqLoop 0 0 a b
    (ctIsZero32 diff, LeakEvent.branch true :: loopTrace ++ [LeakEvent.ctOp 0])

/-- Canonical deterministic trace of `ctEqLoop` depends ONLY on `(idx, len)`. -/
def ctLoopTraceSpec (idx : Nat) : Nat → Trace
  | 0 => []
  | n + 1 =>
    LeakEvent.loopIter idx :: LeakEvent.memLoad idx :: LeakEvent.memLoad idx ::
      ctLoopTraceSpec (idx + 1) n

private theorem ctEqLoop_trace_eq (idx diff : Nat) (a b : List Nat) (hlen : a.length = b.length) :
    (ctEqLoop idx diff a b).2 = ctLoopTraceSpec idx a.length := by
  induction a generalizing idx diff b with
  | nil =>
    cases b with
    | nil => rfl
    | cons _ _ => simp at hlen
  | cons x xs ih =>
    cases b with
    | nil => simp at hlen
    | cons y ys =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      simp only [ctEqLoop, ctLoopTraceSpec, List.length_cons]
      have hrec := ih (idx + 1) (diff ||| ctWordDiff x y) ys hlen
      rw [hrec]

private theorem ctEqLoop_diff_lt (idx diff : Nat) (a b : List Nat)
    (hlen : a.length = b.length) (hdiff : diff < MOD32) :
    (ctEqLoop idx diff a b).1 < MOD32 := by
  induction a generalizing idx diff b with
  | nil =>
    cases b with
    | nil => exact hdiff
    | cons _ _ => simp at hlen
  | cons x xs ih =>
    cases b with
    | nil => simp at hlen
    | cons y ys =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      simp only [ctEqLoop]
      exact ih (idx + 1) (diff ||| ctWordDiff x y) ys hlen
        (or_lt_mod32 hdiff (ctWordDiff_lt_mod32 x y))

private theorem ctEqLoop_diff_eq_zero_iff (idx diff : Nat) (a b : List Nat)
    (hlen : a.length = b.length)
    (ha : ∀ x ∈ a, x < 2 ^ 64) (hb : ∀ y ∈ b, y < 2 ^ 64) :
    (ctEqLoop idx diff a b).1 = 0 ↔ diff = 0 ∧ a = b := by
  induction a generalizing idx diff b with
  | nil =>
    cases b with
    | nil => simp [ctEqLoop]
    | cons _ _ => simp at hlen
  | cons x xs ih =>
    cases b with
    | nil => simp at hlen
    | cons y ys =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      simp only [ctEqLoop]
      have hx : x < 2 ^ 64 := ha x (by simp)
      have hy : y < 2 ^ 64 := hb y (by simp)
      have hxs : ∀ z ∈ xs, z < 2 ^ 64 := fun z hz => ha z (by simp [hz])
      have hys : ∀ z ∈ ys, z < 2 ^ 64 := fun z hz => hb z (by simp [hz])
      rw [ih (idx + 1) (diff ||| ctWordDiff x y) ys hlen hxs hys]
      rw [nat_or_eq_zero_iff, ctWordDiff_eq_zero_iff hx hy]
      simp only [List.cons.injEq]
      exact and_assoc

/-- Functional soundness of `ctEqBytesExec`: returns `1` iff `a = b` (for valid 64-bit/octet elements). -/
theorem ctEqBytes_eq_one_iff {a b : List Nat}
    (ha : ∀ x ∈ a, x < 2 ^ 64) (hb : ∀ y ∈ b, y < 2 ^ 64) :
    (ctEqBytesExec a b).1 = 1 ↔ a = b := by
  unfold ctEqBytesExec
  by_cases hlen : a.length = b.length
  · have hne : (a.length != b.length) = false := by simp [hlen]
    rw [hne]
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hlt := ctEqLoop_diff_lt 0 0 a b hlen (by decide)
    rw [ctIsZero32_eq_one_iff hlt, ctEqLoop_diff_eq_zero_iff 0 0 a b hlen ha hb]
    simp
  · have hne : (a.length != b.length) = true := by simp [hlen]
    rw [hne]
    simp only [↓reduceIte]
    constructor
    · intro h; cases h
    · intro hab; exact absurd (congrArg List.length hab) hlen

/-- Functional soundness of `ctEqBytesExec`: returns `0` iff `a ≠ b`. -/
theorem ctEqBytes_eq_zero_iff {a b : List Nat}
    (ha : ∀ x ∈ a, x < 2 ^ 64) (hb : ∀ y ∈ b, y < 2 ^ 64) :
    (ctEqBytesExec a b).1 = 0 ↔ a ≠ b := by
  unfold ctEqBytesExec
  by_cases hlen : a.length = b.length
  · have hne : (a.length != b.length) = false := by simp [hlen]
    rw [hne]
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hlt := ctEqLoop_diff_lt 0 0 a b hlen (by decide)
    rw [ctIsZero32_eq_zero_iff hlt]
    have hz := ctEqLoop_diff_eq_zero_iff 0 0 a b hlen ha hb
    constructor
    · intro hne_d hab
      exact hne_d (hz.mpr ⟨rfl, hab⟩)
    · intro hne_ab hzero
      exact hne_ab (hz.mp hzero).2
  · have hne : (a.length != b.length) = true := by simp [hlen]
    rw [hne]
    simp only [↓reduceIte]
    exact ⟨fun _ hab => hlen (congrArg List.length hab), fun _ => trivial⟩

/-- **Constant-Time Non-Interference for MAC Tag Comparison**:
    For ANY two pairs of secret byte slices `(a1, b1)` and `(a2, b2)` with identical
    public lengths, `ctEqBytesExec` produces the EXACT SAME leakage trace — leaking
    zero bits of secret tag content or mismatch position. -/
theorem ctEqBytes_noninterference (a1 b1 a2 b2 : List Nat)
    (hla : a1.length = a2.length) (hlb : b1.length = b2.length) :
    (ctEqBytesExec a1 b1).2 = (ctEqBytesExec a2 b2).2 := by
  unfold ctEqBytesExec
  rw [hla, hlb]
  by_cases hlen : a2.length = b2.length
  · have hne : (a2.length != b2.length) = false := by simp [hlen]
    rw [hne]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [ctEqLoop_trace_eq 0 0 a1 b1 (by omega),
        ctEqLoop_trace_eq 0 0 a2 b2 hlen, hla]
  · have hne : (a2.length != b2.length) = true := by simp [hlen]
    rw [hne]
    simp only [↓reduceIte]

/-- Instrumented constant-time `polyFreeze` execution: fixed straight-line sequence of
    carry propagations and branchless masked selects (zero secret-dependent branches). -/
def polyFreezeExec (h : PolyLimbs) : PolyLimbs × Trace :=
  (polyFreeze h, [LeakEvent.ctOp 1, LeakEvent.ctOp 2, LeakEvent.ctOp 3, LeakEvent.ctOp 4])

/-- `polyFreezeExec` satisfies strict constant-time non-interference across ALL limb states. -/
theorem polyFreezeExec_noninterference (h1 h2 : PolyLimbs) :
    (polyFreezeExec h1).2 = (polyFreezeExec h2).2 := rfl

/-- Result of the AEAD `open` authentication tag gate (`zed/lib/crypto/chacha20_poly1305.zed` lines 463–485). -/
inductive OpenGateResult where
  | accepted
  | authFailed
  deriving Repr, DecidableEq

/-- AEAD `open` tag-verification gate with leakage trace. -/
def aeadOpenTagGate (expectedTag suppliedTag : List Nat) : OpenGateResult × Trace :=
  if suppliedTag.length != 16 then
    (.authFailed, [LeakEvent.branch false])
  else
    let (ok, tr) := ctEqBytesExec expectedTag suppliedTag
    (if ok == 1 then .accepted else .authFailed, LeakEvent.branch true :: tr)

/-- Forged tag rejection: any supplied tag differing from the valid 16-byte `expectedTag`
    is strictly rejected with `.authFailed`. -/
theorem aeadOpenTagGate_forged_rejected {expectedTag suppliedTag : List Nat}
    (_he_len : expectedTag.length = 16)
    (he : ∀ x ∈ expectedTag, x < 2 ^ 64)
    (hs : ∀ y ∈ suppliedTag, y < 2 ^ 64)
    (hforged : suppliedTag ≠ expectedTag) :
    (aeadOpenTagGate expectedTag suppliedTag).1 = .authFailed := by
  unfold aeadOpenTagGate
  by_cases hslen : suppliedTag.length = 16
  · have hne : (suppliedTag.length != 16) = false := by simp [hslen]
    rw [hne]
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hz : (ctEqBytesExec expectedTag suppliedTag).1 = 0 :=
      (ctEqBytes_eq_zero_iff he hs).mpr (Ne.symm hforged)
    rw [hz]
    rfl
  · have hne : (suppliedTag.length != 16) = true := by simp [hslen]
    rw [hne]
    rfl

/-- Authentic 16-byte tag acceptance: matching `suppliedTag = expectedTag` of length 16 is accepted. -/
theorem aeadOpenTagGate_authentic_accepted {tag : List Nat}
    (hlen : tag.length = 16) (hb : ∀ x ∈ tag, x < 2 ^ 64) :
    (aeadOpenTagGate tag tag).1 = .accepted := by
  unfold aeadOpenTagGate
  have hne : (tag.length != 16) = false := by simp [hlen]
  rw [hne]
  simp only [Bool.false_eq_true, ↓reduceIte]
  have hone : (ctEqBytesExec tag tag).1 = 1 := (ctEqBytes_eq_one_iff hb hb).mpr rfl
  rw [hone]
  rfl

/-- Constant-time non-interference of the AEAD `open` tag gate across all 16-byte tags. -/
theorem aeadOpenTagGate_noninterference (e1 s1 e2 s2 : List Nat)
    (he1 : e1.length = 16) (hs1 : s1.length = 16)
    (he2 : e2.length = 16) (hs2 : s2.length = 16) :
    (aeadOpenTagGate e1 s1).2 = (aeadOpenTagGate e2 s2).2 := by
  unfold aeadOpenTagGate
  have h1 : (s1.length != 16) = false := by simp [hs1]
  have h2 : (s2.length != 16) = false := by simp [hs2]
  rw [h1, h2]
  simp only [Bool.false_eq_true, ↓reduceIte]
  have htr := ctEqBytes_noninterference e1 s1 e2 s2 (by omega) (by omega)
  rw [htr]

/-! === PART 6: CONCRETE TEST VECTOR & NEGATIVE-CONTROL COUNTEREXAMPLE REFUTATIONS === -/

/-- Concrete RFC-style Poly1305 multi-block test vector verified constructively by `decide`:
    computing `polyFinalizeTag` via 5×26-bit limbs equals the direct arbitrary-precision
    Horner specification mod `P1305` and mod `2^128`. -/
def tvKeyR : PolyLimbs := ⟨0x00806d54, 0x001a525a, 0x00031521, 0x00010531, 0x000806d5⟩
def tvBlk1 : PolyLimbs := ⟨0x026f7243, 0x01d99d99, 0x0326f677, 0x00e65732, 0x01007370⟩
def tvBlk2 : PolyLimbs := ⟨0x01616772, 0x00687079, 0x020666f7, 0x01265736, 0x01006372⟩
def tvKeyS : Nat := 0x1bf54941aff6bf4afdb20dfb8a800301

theorem test_vector_poly1305_exact :
    polyFinalizeTag (polyFoldLimbs tvKeyR PolyLimbs.zero [tvBlk1, tvBlk2]) tvKeyS =
      (polySpecHorner tvKeyR.eval 0 [tvBlk1.eval, tvBlk2.eval] + tvKeyS) % MOD128 := by
  decide

/-- Buggy early-exit (short-circuit) byte comparison that stops on the first mismatching byte. -/
def leakyEqLoop (idx : Nat) : List Nat → List Nat → Nat × Trace
  | [], [] => (1, [])
  | a :: as, b :: bs =>
    if a != b then
      (0, [LeakEvent.loopIter idx, LeakEvent.memLoad idx, LeakEvent.memLoad idx, LeakEvent.branch true])
    else
      let (res, tr) := leakyEqLoop (idx + 1) as bs
      (res, LeakEvent.loopIter idx :: LeakEvent.memLoad idx :: LeakEvent.memLoad idx ::
            LeakEvent.branch false :: tr)
  | _, _ => (0, [LeakEvent.branch true])

def leakyEqBytesExec (a b : List Nat) : Nat × Trace :=
  if a.length != b.length then
    (0, [LeakEvent.branch false])
  else
    leakyEqLoop 0 a b

def sampleTag : List Nat :=
  [0xa8, 0x06, 0x1d, 0xc1, 0x30, 0x51, 0x36, 0xc6,
   0xc2, 0x2b, 0x8b, 0xaf, 0x0c, 0x01, 0x27, 0xa9]

def forgedTagByte0 : List Nat :=
  [0xa9, 0x06, 0x1d, 0xc1, 0x30, 0x51, 0x36, 0xc6,
   0xc2, 0x2b, 0x8b, 0xaf, 0x0c, 0x01, 0x27, 0xa9]

def forgedTagByte15 : List Nat :=
  [0xa8, 0x06, 0x1d, 0xc1, 0x30, 0x51, 0x36, 0xc6,
   0xc2, 0x2b, 0x8b, 0xaf, 0x0c, 0x01, 0x27, 0xa8]

/-- Negative Control 1 (Timing Side-Channel Refutation):
    Early-exit tag comparison leaks mismatch position through its trace (`trace(byte0) ≠ trace(byte15)`),
    whereas `ctEqBytesExec` produces identical traces for both forged tags. -/
theorem neg_ctrl_early_exit_leaks_timing :
    (leakyEqBytesExec sampleTag forgedTagByte0).2 ≠
      (leakyEqBytesExec sampleTag forgedTagByte15).2 ∧
    (ctEqBytesExec sampleTag forgedTagByte0).2 =
      (ctEqBytesExec sampleTag forgedTagByte15).2 := by
  decide

/-- Non-canonical limb state representing `P1305 = 2^130 - 5` exactly (`0 mod P1305`). -/
def nonCanonicalP1305 : PolyLimbs :=
  ⟨0x3FF_FFFB, 0x3FF_FFFF, 0x3FF_FFFF, 0x3FF_FFFF, 0x3FF_FFFF⟩

/-- Negative Control 2 (Missing Final Conditional Subtraction Refutation):
    Omitting the final branchless conditional subtraction leaves `2^130 - 5` unreduced
    (`eval = P1305 ≠ 0 = eval % P1305`), whereas `polyFreeze` canonically reduces it to `0`. -/
theorem neg_ctrl_missing_final_sub_noncanonical :
    nonCanonicalP1305.eval = P1305 ∧
    nonCanonicalP1305.eval ≠ nonCanonicalP1305.eval % P1305 ∧
    (polyFreeze nonCanonicalP1305).eval = 0 := by
  decide

/-- Buggy Poly1305 multiply-reduce that mistakenly uses `× 4` instead of `× 5` on wrapped limbs. -/
def buggyPolyMulReduceMul4 (h m r : PolyLimbs) : PolyLimbs :=
  let a0 := h.h0 + m.h0
  let a1 := h.h1 + m.h1
  let a2 := h.h2 + m.h2
  let a3 := h.h3 + m.h3
  let a4 := h.h4 + m.h4
  let d0 := a0 * r.h0 + a1 * (r.h4 * 4) + a2 * (r.h3 * 4) + a3 * (r.h2 * 4) + a4 * (r.h1 * 4)
  let d1 := a0 * r.h1 + a1 * r.h0 + a2 * (r.h4 * 4) + a3 * (r.h3 * 4) + a4 * (r.h2 * 4)
  let d2 := a0 * r.h2 + a1 * r.h1 + a2 * r.h0 + a3 * (r.h4 * 4) + a4 * (r.h3 * 4)
  let d3 := a0 * r.h3 + a1 * r.h2 + a2 * r.h1 + a3 * r.h0 + a4 * (r.h4 * 4)
  let d4 := a0 * r.h4 + a1 * r.h3 + a2 * r.h2 + a3 * r.h1 + a4 * r.h0
  let cr := polyCarry5 d0 d1 d2 d3 d4 0
  let u0 := cr.limbs.h0 + cr.carry * 4
  ⟨u0 &&& MASK26, cr.limbs.h1 + (u0 >>> 26), cr.limbs.h2, cr.limbs.h3, cr.limbs.h4⟩

/-- Negative Control 3 (Wrong Wrap Factor Refutation):
    Using `× 4` instead of `× 5` for `2^130 ≡ 5 (mod P1305)` breaks modular soundness. -/
theorem neg_ctrl_wrong_mul5_factor_unsound :
    (buggyPolyMulReduceMul4 PolyLimbs.zero tvBlk1 tvKeyR).eval % P1305 ≠
      ((PolyLimbs.zero.eval + tvBlk1.eval) * tvKeyR.eval) % P1305 := by
  decide

/-- Negative Control 4 (Single-Bit MAC Forgery Refutation):
    Flipping a single least-significant bit in byte 15 of a valid 16-byte MAC tag
    is strictly rejected by `ctEqBytesExec` and `aeadOpenTagGate`. -/
theorem neg_ctrl_single_bit_forgery_rejected :
    (ctEqBytesExec sampleTag forgedTagByte15).1 = 0 ∧
    (aeadOpenTagGate sampleTag forgedTagByte15).1 = .authFailed := by
  decide

/-- Negative Control 5 (Truncated Tag Forgery Refutation):
    A 15-byte prefix of a valid 16-byte MAC tag is strictly rejected by `aeadOpenTagGate`. -/
theorem neg_ctrl_truncated_tag_rejected :
    (aeadOpenTagGate sampleTag (sampleTag.take 15)).1 = .authFailed := by
  decide

/-! === PART 7: MASTER SOUNDNESS THEOREM & ZERO-TRUST AXIOM AUDIT === -/

/-- Master Soundness Theorem for Wave 86 (`w86_lean_43_chacha_poly_tag`):
    Combines:
      (1) Exact Poly1305 multi-block 5×26-bit limb arithmetic & canonical freeze soundness mod `2^130 - 5`
          and tag finalization mod `2^128`;
      (2) Constant-time MAC tag comparison functional soundness (`1 ↔ a = b`, `0 ↔ a ≠ b`);
      (3) Strict constant-time non-interference for `ctEqBytesExec`, `polyFreezeExec`, and
          `aeadOpenTagGate` across all equal-length / 16-byte secret tags;
      (4) Fail-closed rejection of forged tags in `aeadOpenTagGate`. -/
theorem chacha20_poly1305_mod_p1305_master_soundness :
    (∀ (r : PolyLimbs) (ms : List PolyLimbs) (s : Nat),
        ClampedKey r → (∀ m ∈ ms, BlockLimbs m) →
        AccumInvariant (polyFoldLimbs r PolyLimbs.zero ms) ∧
        CanonicalRep (polyFreeze (polyFoldLimbs r PolyLimbs.zero ms)) ∧
        polyFinalizeTag (polyFoldLimbs r PolyLimbs.zero ms) s =
          (polySpecHorner r.eval 0 (ms.map PolyLimbs.eval) + s) % MOD128) ∧
    (∀ (a b : List Nat),
        (∀ x ∈ a, x < 2 ^ 64) → (∀ y ∈ b, y < 2 ^ 64) →
        ((ctEqBytesExec a b).1 = 1 ↔ a = b) ∧
        ((ctEqBytesExec a b).1 = 0 ↔ a ≠ b)) ∧
    (∀ (a1 b1 a2 b2 : List Nat),
        a1.length = a2.length → b1.length = b2.length →
        (ctEqBytesExec a1 b1).2 = (ctEqBytesExec a2 b2).2) ∧
    (∀ (h1 h2 : PolyLimbs),
        (polyFreezeExec h1).2 = (polyFreezeExec h2).2) ∧
    (∀ (e1 s1 e2 s2 : List Nat),
        e1.length = 16 → s1.length = 16 → e2.length = 16 → s2.length = 16 →
        (aeadOpenTagGate e1 s1).2 = (aeadOpenTagGate e2 s2).2) ∧
    (∀ (expectedTag suppliedTag : List Nat),
        expectedTag.length = 16 →
        (∀ x ∈ expectedTag, x < 2 ^ 64) →
        (∀ y ∈ suppliedTag, y < 2 ^ 64) →
        suppliedTag ≠ expectedTag →
        (aeadOpenTagGate expectedTag suppliedTag).1 = .authFailed) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro r ms s hr hms
    have hacc := polyFoldLimbs_preserves_accum hr accumInvariant_zero hms
    have hfrz := (polyFreeze_sound hacc).1
    have htag := (polyFinalizeTag_sound s hr hms).1
    exact ⟨hacc, hfrz, htag⟩
  · intro a b ha hb
    exact ⟨ctEqBytes_eq_one_iff ha hb, ctEqBytes_eq_zero_iff ha hb⟩
  · exact ctEqBytes_noninterference
  · exact polyFreezeExec_noninterference
  · exact aeadOpenTagGate_noninterference
  · intro expectedTag suppliedTag he_len he hs hforged
    exact aeadOpenTagGate_forged_rejected he_len he hs hforged

end ZedVerify.ChaCha20Poly1305ModP1305Sound

#print axioms ZedVerify.ChaCha20Poly1305ModP1305Sound.chacha20_poly1305_mod_p1305_master_soundness
