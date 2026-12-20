/-
  ZedVerify.SmallBytesMakeZeroAlloc — Zero-trust Lean 4 (`--trust=0`) soundness proofs for inline
  14-byte register-packed `SmallBytes` `BytesMake` lowering: (1) 112-bit payload + 4-bit length
  `(ct, cp)` round-trip (`len ≤ 14`), zero-padding, lane extraction & O(1) slice; (2) `[0, 255]`
  validation (+ branchless `BitVec 64` guard) rejecting `< 0`/`≥ 256` with `#outOfBounds`, zero
  heap mutation; (3) inline vs heap observational equivalence (`len`/`get`/`slice`/`eq`); (4) `≥ 15`
  heap fallback; (5) negative controls for missing length-cap (`15`,`16`) and byte-range guards.
-/
namespace ZedVerify.SmallBytesMakeZeroAlloc
/-! ## Section 1: Register-Packed `SmallBytes`, Heap Model & Lowering Semantics -/
def SMALL_BYTES_TAG : Nat := 7
def SMALL_INLINE_CAP : Nat := 14
/-- 128-bit `SmallBytes` `(ct, cp)`: `ct` = `[tag(8b), len(4b), 0(4b), b0..b5]`; `cp` = `[b6..b13]`. -/
structure SmallBytesReg where
  ct : BitVec 64
  cp : BitVec 64
  deriving DecidableEq, Repr
def AllBytes (bs : List Nat) : Prop := ∀ b, b ∈ bs → b < 256
def packBytesNat : List Nat → Nat | [] => 0 | b :: r => b + 256 * packBytesNat r
def unpackBytesN (p : Nat) : Nat → List Nat | 0 => [] | n + 1 => (p % 256) :: unpackBytesN (p / 256) n
def extractByte (p i : Nat) : Nat := (p / 2 ^ (8 * i)) % 256
def mkSmallReg (len p112 : Nat) : SmallBytesReg :=
  { ct := BitVec.ofNat 64 (SMALL_BYTES_TAG + (len % 16) * 2 ^ 8 + (p112 % 2 ^ 48) * 2 ^ 16)
    cp := BitVec.ofNat 64 (p112 / 2 ^ 48) }
def packSmallBytes (bs : List Nat) : SmallBytesReg := mkSmallReg bs.length (packBytesNat bs % 2 ^ 112)
def SmallBytesReg.decodeTag (r : SmallBytesReg) : Nat := r.ct.toNat % 256
def SmallBytesReg.decodeLen (r : SmallBytesReg) : Nat := (r.ct.toNat / 2 ^ 8) % 16
def SmallBytesReg.decodePayload112 (r : SmallBytesReg) : Nat := (r.ct.toNat / 2 ^ 16) + r.cp.toNat * 2 ^ 48
def SmallBytesReg.unpack (r : SmallBytesReg) : List Nat := unpackBytesN r.decodePayload112 r.decodeLen
def SmallBytesReg.getRegByte (r : SmallBytesReg) (i : Nat) : Nat :=
  if i < 6 then (r.ct.toNat / 2 ^ (8 * (i + 2))) % 256 else (r.cp.toNat / 2 ^ (8 * (i - 6))) % 256
def SmallBytesReg.getReg (r : SmallBytesReg) (idx : Int) : Option Nat :=
  if 0 ≤ idx ∧ idx < (r.decodeLen : Int) then some (r.getRegByte idx.toNat) else none
def SmallBytesReg.sliceReg (r : SmallBytesReg) (s e : Nat) : Option SmallBytesReg :=
  if s ≤ e ∧ e ≤ r.decodeLen then
    some (mkSmallReg (e - s) ((r.decodePayload112 / 2 ^ (8 * s)) % 2 ^ (8 * (e - s)))) else none
abbrev Handle := Nat
structure BytesHeap where
  objs   : List (List Nat)
  allocs : Nat
  deriving DecidableEq, Repr
def BytesHeap.allocBytes (h : BytesHeap) (bs : List Nat) : Handle × BytesHeap :=
  (h.objs.length, { objs := h.objs ++ [bs], allocs := h.allocs + 1 })
def BytesHeap.readBytes (h : BytesHeap) (p : Handle) : Option (List Nat) := h.objs[p]?
inductive BytesVal where | small (reg : SmallBytesReg) | heap (ptr : Handle) deriving DecidableEq, Repr
inductive BytesErr where | outOfBounds deriving DecidableEq, Repr
inductive MakeResult where | ok (val : BytesVal) (heap : BytesHeap)
  | err (code : BytesErr) (heap : BytesHeap) deriving DecidableEq, Repr
def isValidByteInt (x : Int) : Bool := decide (0 ≤ x) && decide (x ≤ 255)
def validateBytes : List Int → Option (List Nat)
  | [] => some []
  | x :: r => if isValidByteInt x then (validateBytes r).map (x.toNat :: ·) else none
def refBytesMake (h : BytesHeap) (xs : List Int) : MakeResult :=
  match validateBytes xs with
  | none => .err .outOfBounds h | some bs => let (p, h') := h.allocBytes bs; .ok (.heap p) h'
def lowerBytesMake (h : BytesHeap) (xs : List Int) : MakeResult :=
  match validateBytes xs with
  | none => .err .outOfBounds h
  | some bs => if bs.length ≤ SMALL_INLINE_CAP then .ok (.small (packSmallBytes bs)) h
               else let (p, h') := h.allocBytes bs; .ok (.heap p) h'
def bytesView (h : BytesHeap) : BytesVal → Option (List Nat)
  | .small r => some r.unpack | .heap p => h.readBytes p
def bytesLen (h : BytesHeap) : BytesVal → Option Nat
  | .small r => some r.decodeLen | .heap p => (h.readBytes p).map List.length
def bytesGet (h : BytesHeap) (v : BytesVal) (idx : Int) : Option Nat :=
  match v with
  | .small r => r.getReg idx
  | .heap p => match h.readBytes p with | none => none | some bs => if 0 ≤ idx then bs[idx.toNat]? else none
def bytesSlice (h : BytesHeap) (v : BytesVal) (s e : Nat) : Option (BytesVal × BytesHeap) :=
  match v with
  | .small r => (r.sliceReg s e).map (fun r' => (.small r', h))
  | .heap p => match h.readBytes p with
      | none => none
      | some bs => if s ≤ e ∧ e ≤ bs.length then
          let (p', h') := h.allocBytes ((bs.drop s).take (e - s)); some (.heap p', h') else none
def bytesEq (h1 : BytesHeap) (v1 : BytesVal) (h2 : BytesHeap) (v2 : BytesVal) : Bool :=
  match v1, v2 with
  | .small r1, .small r2 => decide (r1 = r2)
  | _, _ => match bytesView h1 v1, bytesView h2 v2 with
      | some b1, some b2 => decide (b1 = b2) | _, _ => false
/-- Negative controls: missing `len ≤ 14` cap, and missing `[0, 255]` range check. -/
def buggyBytesMakeNoLenCap (h : BytesHeap) (xs : List Int) : MakeResult :=
  match validateBytes xs with | none => .err .outOfBounds h | some bs => .ok (.small (packSmallBytes bs)) h
def buggyBytesMakeNoRangeGuard (h : BytesHeap) (xs : List Int) : MakeResult :=
  let bs := xs.map (fun x => (x % 256).toNat)
  if bs.length ≤ SMALL_INLINE_CAP then .ok (.small (packSmallBytes bs)) h
  else let (p, h') := h.allocBytes bs; .ok (.heap p) h'
/-! ## Section 2: 112-Bit Payload + 4-Bit Length Packing, Extraction & Slicing -/
/-- Theorem 1: Packed bytes fit strictly below `2^(8 * len)` (and `< 2^112` for `len ≤ 14`). -/
theorem packBytesNat_lt (bs : List Nat) (hbs : AllBytes bs) :
    packBytesNat bs < 2 ^ (8 * bs.length) ∧
    (bs.length ≤ SMALL_INLINE_CAP → packBytesNat bs < 2 ^ 112) := by
  have hlt : packBytesNat bs < 2 ^ (8 * bs.length) := by
    induction bs with
    | nil => decide
    | cons b r ih =>
        have hb := hbs b (List.mem_cons_self ..)
        have hr := ih (fun x hx => hbs x (List.mem_cons_of_mem _ hx))
        simp only [packBytesNat, List.length_cons,
          show 2 ^ (8 * (r.length + 1)) = 256 * 2 ^ (8 * r.length) by
            rw [Nat.mul_add, Nat.pow_add, Nat.mul_comm]]; omega
  exact ⟨hlt, fun hl => Nat.lt_of_lt_of_le hlt
    (Nat.pow_le_pow_right (by omega) (by unfold SMALL_INLINE_CAP at hl; omega))⟩
/-- info: 'ZedVerify.SmallBytesMakeZeroAlloc.packBytesNat_lt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.SmallBytesMakeZeroAlloc.packBytesNat_lt
/-- Theorem 2: Unpacking `len` bytes from `packBytesNat bs` recovers `bs` identically. -/
theorem unpack_pack_nat (bs : List Nat) (hbs : AllBytes bs) :
    unpackBytesN (packBytesNat bs) bs.length = bs := by
  induction bs with
  | nil => rfl
  | cons b r ih =>
      have hb := hbs b (List.mem_cons_self ..); simp only [List.length_cons, packBytesNat, unpackBytesN]
      rw [show (b + 256 * packBytesNat r) % 256 = b by omega,
        show (b + 256 * packBytesNat r) / 256 = packBytesNat r by omega,
        ih (fun x hx => hbs x (List.mem_cons_of_mem _ hx))]
/-- info: 'ZedVerify.SmallBytesMakeZeroAlloc.unpack_pack_nat' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.SmallBytesMakeZeroAlloc.unpack_pack_nat
/-- Theorem 3: `extractByte` recovers `bs[i]` for `i < len` and `0` beyond `len`. -/
theorem extract_pack_nat (bs : List Nat) (hbs : AllBytes bs) (i : Nat) :
    (∀ h : i < bs.length, extractByte (packBytesNat bs) i = bs[i]) ∧
    (bs.length ≤ i → extractByte (packBytesNat bs) i = 0) := by
  induction bs generalizing i with
  | nil => exact ⟨fun h => False.elim (Nat.not_lt_zero _ h), fun _ => by simp [extractByte, packBytesNat]⟩
  | cons b r ih =>
      have hb := hbs b (List.mem_cons_self ..); have hr := ih (fun x hx => hbs x (List.mem_cons_of_mem _ hx))
      cases i with
      | zero => exact ⟨fun _ => by simp only [extractByte, packBytesNat, Nat.mul_zero, Nat.pow_zero,
          Nat.div_one, List.getElem_cons_zero]; omega, fun h => by simp at h⟩
      | succ k =>
          have hs : extractByte (packBytesNat (b :: r)) (k + 1) = extractByte (packBytesNat r) k := by
            simp only [extractByte, packBytesNat,
              show 2 ^ (8 * (k + 1)) = 256 * 2 ^ (8 * k) by rw [Nat.mul_add, Nat.pow_add, Nat.mul_comm],
              ← Nat.div_div_eq_div_mul, show (b + 256 * packBytesNat r) / 256 = packBytesNat r by omega]
          rw [hs]; exact ⟨fun h => (hr k).1 (Nat.lt_of_succ_lt_succ h),
            fun h => (hr k).2 (Nat.le_of_succ_le_succ h)⟩
/-- info: 'ZedVerify.SmallBytesMakeZeroAlloc.extract_pack_nat' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.SmallBytesMakeZeroAlloc.extract_pack_nat
/-- Theorem 4: Exact 112-bit payload + 4-bit length + 8-bit tag round-trip for `len ≤ 14`. -/
theorem packSmall_rt (bs : List Nat) (hlen : bs.length ≤ SMALL_INLINE_CAP) (hbs : AllBytes bs) :
    let r := packSmallBytes bs
    r.decodeTag = SMALL_BYTES_TAG ∧ r.decodeLen = bs.length ∧
    r.decodePayload112 = packBytesNat bs ∧ r.unpack = bs := by
  have hp := (packBytesNat_lt bs hbs).2 hlen
  have hlo := Nat.mod_lt (packBytesNat bs) (by decide : 0 < 2 ^ 48)
  have hct : (packSmallBytes bs).ct.toNat =
      SMALL_BYTES_TAG + bs.length * 2 ^ 8 + (packBytesNat bs % 2 ^ 48) * 2 ^ 16 := by
    dsimp only [packSmallBytes, mkSmallReg]
    rw [Nat.mod_eq_of_lt (by unfold SMALL_INLINE_CAP at hlen; omega), Nat.mod_eq_of_lt hp,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold SMALL_BYTES_TAG SMALL_INLINE_CAP at *; omega)]
  have hcp : (packSmallBytes bs).cp.toNat = packBytesNat bs / 2 ^ 48 := by
    dsimp only [packSmallBytes, mkSmallReg]
    rw [Nat.mod_eq_of_lt hp, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hL : (packSmallBytes bs).decodeLen = bs.length := by
    unfold SmallBytesReg.decodeLen; rw [hct]; unfold SMALL_BYTES_TAG SMALL_INLINE_CAP at *; omega
  have hP : (packSmallBytes bs).decodePayload112 = packBytesNat bs := by
    unfold SmallBytesReg.decodePayload112; rw [hct, hcp]; unfold SMALL_BYTES_TAG SMALL_INLINE_CAP at *; omega
  exact ⟨by unfold SmallBytesReg.decodeTag; rw [hct]; unfold SMALL_BYTES_TAG; omega,
    hL, hP, by unfold SmallBytesReg.unpack; rw [hP, hL]; exact unpack_pack_nat bs hbs⟩
/-- info: 'ZedVerify.SmallBytesMakeZeroAlloc.packSmall_rt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.SmallBytesMakeZeroAlloc.packSmall_rt
/-- Theorem 5: Direct `(ct, cp)` register extraction equals `extractByte` + mod-64 shift. -/
theorem getRegByte_exact (r : SmallBytesReg) (i : Nat) (hi : i < SMALL_INLINE_CAP) :
    r.getRegByte i = extractByte r.decodePayload112 i ∧
    (i < 6 → ((i + 2) * 8) % 64 = 8 * (i + 2)) ∧ (6 ≤ i → ((i + 2) * 8) % 64 = 8 * (i - 6)) := by
  unfold SMALL_INLINE_CAP at hi; refine ⟨?_, fun _ => by omega, fun _ => by omega⟩
  have hctLt := r.ct.isLt; have hLLt : r.ct.toNat / 2 ^ 16 < 2 ^ 48 := by omega
  unfold SmallBytesReg.getRegByte extractByte SmallBytesReg.decodePayload112; split
  · next hlt =>
      have hp2 : 2 ^ 48 = 2 ^ (8 * i) * (256 * 2 ^ (40 - 8 * i)) := by
        rw [show 48 = 8 * i + (8 + (40 - 8 * i)) by omega, Nat.pow_add, Nat.pow_add]
      have hre : r.cp.toNat * (2 ^ (8 * i) * (256 * 2 ^ (40 - 8 * i))) =
          2 ^ (8 * i) * (256 * (r.cp.toNat * 2 ^ (40 - 8 * i))) := by
        rw [← Nat.mul_assoc, Nat.mul_comm r.cp.toNat _, Nat.mul_assoc,
          ← Nat.mul_assoc r.cp.toNat 256, Nat.mul_comm r.cp.toNat 256, Nat.mul_assoc]
      rw [show 2 ^ (8 * (i + 2)) = 2 ^ 16 * 2 ^ (8 * i) by rw [Nat.mul_add, Nat.pow_add, Nat.mul_comm],
        ← Nat.div_div_eq_div_mul, hp2, hre,
        Nat.add_mul_div_left _ _ (Nat.pow_pos (by omega)), Nat.add_mul_mod_self_left]
  · next hge =>
      rw [show 2 ^ (8 * i) = 2 ^ 48 * 2 ^ (8 * (i - 6)) by
          rw [show 8 * i = 48 + 8 * (i - 6) by omega, Nat.pow_add], ← Nat.div_div_eq_div_mul,
        show (r.ct.toNat / 2 ^ 16 + r.cp.toNat * 2 ^ 48) / 2 ^ 48 = r.cp.toNat by omega]
/-- info: 'ZedVerify.SmallBytesMakeZeroAlloc.getRegByte_exact' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.SmallBytesMakeZeroAlloc.getRegByte_exact
/-- Theorem 6: Right-shifting `packBytesNat` drops bytes; masking mod `2^(8*count)` takes. -/
theorem pack_shift_mask (bs : List Nat) (hbs : AllBytes bs) (start count : Nat) :
    packBytesNat bs / 2 ^ (8 * start) = packBytesNat (bs.drop start) ∧
    packBytesNat bs % 2 ^ (8 * count) = packBytesNat (bs.take count) := by
  constructor
  · induction start generalizing bs with
    | zero => simp
    | succ k ih => cases bs with
      | nil => simp [packBytesNat]
      | cons b r =>
        have hb := hbs b (List.mem_cons_self ..)
        simp only [packBytesNat, List.drop_succ_cons, ← Nat.div_div_eq_div_mul,
          show 2 ^ (8 * (k + 1)) = 256 * 2 ^ (8 * k) by rw [Nat.mul_add, Nat.pow_add, Nat.mul_comm],
          show (b + 256 * packBytesNat r) / 256 = packBytesNat r by omega]
        exact ih r (fun x hx => hbs x (List.mem_cons_of_mem _ hx))
  · induction count generalizing bs with
    | zero => simp [packBytesNat, Nat.mod_one]
    | succ k ih => cases bs with
      | nil => simp [packBytesNat]
      | cons b r =>
        have hb := hbs b (List.mem_cons_self ..)
        have hmdLt := Nat.mod_lt (packBytesNat r) (Nat.pow_pos (by omega) : 0 < 2 ^ (8 * k))
        have hd : b + 256 * packBytesNat r = (b + 256 * (packBytesNat r % 2 ^ (8 * k))) +
            (256 * 2 ^ (8 * k)) * (packBytesNat r / 2 ^ (8 * k)) := by
          conv => lhs; rw [← Nat.div_add_mod (packBytesNat r) (2 ^ (8 * k))]
          rw [Nat.mul_add, Nat.mul_assoc]; omega
        simp only [packBytesNat, List.take_succ_cons,
          show 2 ^ (8 * (k + 1)) = 256 * 2 ^ (8 * k) by rw [Nat.mul_add, Nat.pow_add, Nat.mul_comm]]
        rw [hd, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega),
          ih r (fun x hx => hbs x (List.mem_cons_of_mem _ hx))]
/-- info: 'ZedVerify.SmallBytesMakeZeroAlloc.pack_shift_mask' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.SmallBytesMakeZeroAlloc.pack_shift_mask

/-- Theorem 7: O(1) register shift-and-mask `sliceReg` matches `(bs.drop s).take (e - s)`. -/
theorem sliceReg_exact (bs : List Nat) (hlen : bs.length ≤ SMALL_INLINE_CAP)
    (hbs : AllBytes bs) (s e : Nat) :
    (s ≤ e ∧ e ≤ bs.length → let sub := (bs.drop s).take (e - s)
      (packSmallBytes bs).sliceReg s e = some (packSmallBytes sub) ∧ (packSmallBytes sub).unpack = sub) ∧
    (¬(s ≤ e ∧ e ≤ bs.length) → (packSmallBytes bs).sliceReg s e = none) := by
  have hrt := packSmall_rt bs hlen hbs
  refine ⟨fun hok => ?_, fun hb => by unfold SmallBytesReg.sliceReg; rw [hrt.2.1, ite_eq_right hb]⟩
  let sub := (bs.drop s).take (e - s)
  have hD : AllBytes (bs.drop s) := fun x hx => hbs x (List.mem_of_mem_drop hx)
  have hSB : AllBytes sub := fun x hx => hD x (List.mem_of_mem_take hx)
  have hSL : sub.length = e - s := by simp only [sub, List.length_take, List.length_drop]; omega
  have hSC : sub.length ≤ SMALL_INLINE_CAP := by omega
  have hPay : (packBytesNat bs / 2 ^ (8 * s)) % 2 ^ (8 * (e - s)) = packBytesNat sub := by
    rw [(pack_shift_mask bs hbs s 0).1]; exact (pack_shift_mask (bs.drop s) hD 0 (e - s)).2
  refine ⟨?_, (packSmall_rt sub hSC hSB).2.2.2⟩
  dsimp only [SmallBytesReg.sliceReg]; rw [hrt.2.1, ite_eq_left hok, hrt.2.2.1, hPay]
  dsimp only [packSmallBytes]; rw [hSL, Nat.mod_eq_of_lt ((packBytesNat_lt sub hSB).2 hSC)]
/-- info: 'ZedVerify.SmallBytesMakeZeroAlloc.sliceReg_exact' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.SmallBytesMakeZeroAlloc.sliceReg_exact

/-- Theorem 8: Bit-for-bit `(ct, cp)` register equality iff byte-sequence equality. -/
theorem reg_eq_iff_bytes (bs1 bs2 : List Nat) (h1 : bs1.length ≤ SMALL_INLINE_CAP)
    (h2 : bs2.length ≤ SMALL_INLINE_CAP) (hb1 : AllBytes bs1) (hb2 : AllBytes bs2) :
    packSmallBytes bs1 = packSmallBytes bs2 ↔ bs1 = bs2 :=
  ⟨fun heq => by have hu := congrArg SmallBytesReg.unpack heq
                 rw [(packSmall_rt bs1 h1 hb1).2.2.2, (packSmall_rt bs2 h2 hb2).2.2.2] at hu; exact hu,
   fun heq => heq ▸ rfl⟩
/-- info: 'ZedVerify.SmallBytesMakeZeroAlloc.reg_eq_iff_bytes' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.SmallBytesMakeZeroAlloc.reg_eq_iff_bytes

/-! ## Section 3: Byte-Range Validation `[0, 255]` & Zero-Mutation Rejection -/

/-- Theorem 9: Unsigned `x.toNat < 256` iff signed `0 ≤ x.toInt ≤ 255`, plus OR aggregation. -/
theorem u8_range_guard (x y : BitVec 64) :
    ((0 ≤ x.toInt ∧ x.toInt ≤ 255) ↔ x.toNat < 256) ∧
    ((x ||| y).toNat < 256 ↔ (x.toNat < 256 ∧ y.toNat < 256)) := by
  have hS : ∀ v : BitVec 64, v.toNat < 256 ↔ v >>> 8 = 0#64 := fun v =>
    ⟨fun h => BitVec.eq_of_toNat_eq (by simp only [BitVec.toNat_ushiftRight, BitVec.toNat_zero]; omega),
     fun h => by have h0 := congrArg BitVec.toNat h
                 simp only [BitVec.toNat_ushiftRight, BitVec.toNat_zero] at h0; omega⟩
  constructor
  · have hxLt := x.isLt; rw [BitVec.toInt_eq_toNat_cond x]
    refine Decidable.byCases (p := 2 * x.toNat < 2 ^ 64) (fun h => by rw [ite_eq_left h]; omega)
      (fun h => by rw [ite_eq_right h]
                   have : (x.toNat : Int) < ((2 ^ 64 : Nat) : Int) := Int.ofNat_lt.mpr hxLt; omega)
  · rw [hS (x ||| y), hS x, hS y]; refine ⟨fun hor => ?_, fun ⟨hx, hy⟩ => ?_⟩
    · constructor <;> (
        apply BitVec.eq_of_getLsbD_eq; intro i hi; have hb := congrArg (fun v => v.getLsbD i) hor
        simp only [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_or, BitVec.getLsbD_zero] at hb ⊢
        cases h1 : x.getLsbD (8 + i) <;> cases h2 : y.getLsbD (8 + i) <;> simp [h1, h2] at hb ⊢)
    · apply BitVec.eq_of_getLsbD_eq; intro i hi
      have hbx := congrArg (fun v => v.getLsbD i) hx; have hby := congrArg (fun v => v.getLsbD i) hy
      simp only [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_or, BitVec.getLsbD_zero] at hbx hby ⊢
      simp [hbx, hby]
/-- info:
'ZedVerify.SmallBytesMakeZeroAlloc.u8_range_guard' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ZedVerify.SmallBytesMakeZeroAlloc.u8_range_guard

/-- Theorem 10: Complete specification of `validateBytes` (`some` soundness + `none` iff OOB). -/
theorem validate_spec (xs : List Int) :
    (∀ bs, validateBytes xs = some bs →
      bs.length = xs.length ∧ AllBytes bs ∧ bs.map Int.ofNat = xs ∧ (∀ x, x ∈ xs → 0 ≤ x ∧ x ≤ 255)) ∧
    ((∀ x, x ∈ xs → 0 ≤ x ∧ x ≤ 255) → ∃ bs, validateBytes xs = some bs) ∧
    (validateBytes xs = none ↔ (∃ x, x ∈ xs ∧ (x < 0 ∨ 256 ≤ x))) := by
  induction xs with
  | nil =>
      refine ⟨fun bs h => ?_, fun _ => ⟨[], rfl⟩, ⟨(fun h => nomatch h), (fun ⟨_, m, _⟩ => nomatch m)⟩⟩
      injection h with he; subst he; exact ⟨rfl, (fun _ m => nomatch m), rfl, (fun _ m => nomatch m)⟩
  | cons x r ih =>
      have hOk : ∀ (h : 0 ≤ x ∧ x ≤ 255), isValidByteInt x = true := fun h => by
        unfold isValidByteInt; rw [decide_eq_true h.1, decide_eq_true h.2]; rfl
      refine ⟨fun bs h => ?_, fun ha => ?_, ⟨fun hn => ?_, fun ⟨y, hy, hb⟩ => ?_⟩⟩
      · unfold validateBytes at h; cases hok : isValidByteInt x <;> rw [hok] at h
        · cases h
        · have hx : 0 ≤ x ∧ x ≤ 255 := by
            unfold isValidByteInt at hok; simp only [Bool.and_eq_true, decide_eq_true_eq] at hok; exact hok
          cases hs : validateBytes r <;> rw [hs] at h
          · cases h
          · dsimp only [Option.map] at h; injection h with he; subst he; obtain ⟨hl, hb, hm, ha⟩ := ih.1 _ hs
            exact ⟨by simp [hl], fun b m => by cases m with | head => omega | tail _ t => exact hb b t,
              by simp only [List.map_cons, hm, Int.ofNat_eq_natCast, Int.toNat_of_nonneg hx.1],
              fun y m => by cases m with | head => exact hx | tail _ t => exact ha y t⟩
      · obtain ⟨tl, ht⟩ := ih.2.1 (fun y hy => ha y (List.mem_cons_of_mem _ hy))
        exact ⟨x.toNat :: tl, by unfold validateBytes; rw [hOk (ha x (List.mem_cons_self ..)), ht]; rfl⟩
      · unfold validateBytes at hn; cases hv : isValidByteInt x <;> rw [hv] at hn
        · exact ⟨x, List.mem_cons_self .., Decidable.byCases (p := 0 ≤ x)
            (fun h0 => Or.inr (Decidable.byCases (p := x ≤ 255)
              (fun h1 => by rw [hOk ⟨h0, h1⟩] at hv; cases hv) (fun _ => by omega)))
            (fun _ => Or.inl (by omega))⟩
        · cases hs : validateBytes r <;> rw [hs] at hn
          · obtain ⟨y, hy, hb⟩ := ih.2.2.mp hs; exact ⟨y, List.mem_cons_of_mem _ hy, hb⟩
          · cases hn
      · unfold validateBytes; cases hy with
        | head =>
            unfold isValidByteInt; cases hb with
            | inl _ => rw [decide_eq_false (by omega : ¬(0 ≤ x)), Bool.false_and]; rfl
            | inr _ => rw [decide_eq_false (by omega : ¬(x ≤ 255)), Bool.and_false]; rfl
        | tail _ htl => cases isValidByteInt x with | false => rfl | true => rw [ih.2.2.mpr ⟨y, htl, hb⟩]; rfl
/-- info: 'ZedVerify.SmallBytesMakeZeroAlloc.validate_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.SmallBytesMakeZeroAlloc.validate_spec

/-- Theorem 11: Negative or `≥ 256` inputs return `#outOfBounds` with zero heap mutation. -/
theorem reject_bad_byte (h : BytesHeap) (xs : List Int) (hBad : ∃ x, x ∈ xs ∧ (x < 0 ∨ 256 ≤ x)) :
    lowerBytesMake h xs = .err .outOfBounds h ∧ refBytesMake h xs = .err .outOfBounds h := by
  have hn := (validate_spec xs).2.2.mpr hBad
  exact ⟨by unfold lowerBytesMake; rw [hn], by unfold refBytesMake; rw [hn]⟩
/-- info: 'ZedVerify.SmallBytesMakeZeroAlloc.reject_bad_byte' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.SmallBytesMakeZeroAlloc.reject_bad_byte

/-! ## Section 4: Inline Zero-Alloc, Observational Equivalence & `len ≥ 15` Fallback -/

/-- Theorem 12: Valid `len ≤ 14` inputs lower to `SmallBytesReg` (`0` allocs, unchanged `h`). -/
theorem inline_zero_alloc (h : BytesHeap) (xs : List Int)
    (hlen : xs.length ≤ SMALL_INLINE_CAP) (hRange : ∀ x, x ∈ xs → 0 ≤ x ∧ x ≤ 255) :
    ∃ bs r p hRef, validateBytes xs = some bs ∧ lowerBytesMake h xs = .ok (.small r) h ∧
      refBytesMake h xs = .ok (.heap p) hRef ∧ r = packSmallBytes bs ∧
      r.decodeTag = SMALL_BYTES_TAG ∧ r.decodeLen = xs.length ∧ r.unpack = bs ∧
      hRef.readBytes p = some bs ∧ bs.map Int.ofNat = xs ∧ hRef.allocs = h.allocs + 1 := by
  obtain ⟨bs, hval⟩ := (validate_spec xs).2.1 hRange
  obtain ⟨hblen, hbytes, hmap, _⟩ := (validate_spec xs).1 bs hval
  have hcap : bs.length ≤ SMALL_INLINE_CAP := hblen ▸ hlen; have hrt := packSmall_rt bs hcap hbytes
  exact ⟨bs, packSmallBytes bs, h.objs.length, (h.allocBytes bs).2, hval,
    by unfold lowerBytesMake; rw [hval]; dsimp only; rw [ite_eq_left hcap],
    by unfold refBytesMake; rw [hval]; rfl, rfl, hrt.1, hblen ▸ hrt.2.1, hrt.2.2.2,
    by simp [BytesHeap.readBytes, BytesHeap.allocBytes], hmap, rfl⟩
/-- info: 'ZedVerify.SmallBytesMakeZeroAlloc.inline_zero_alloc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.SmallBytesMakeZeroAlloc.inline_zero_alloc

/-- Theorem 13: Observational equivalence between inline `SmallBytes` and heap `Bytes`
    across `len`, `get`, `slice`, and equality (`bytesEq`). -/
theorem small_heap_equiv (h1 h2 : BytesHeap) (p : Handle) (bs : List Nat)
    (hlen : bs.length ≤ SMALL_INLINE_CAP) (hbs : AllBytes bs) (hp : h2.readBytes p = some bs) :
    let r := packSmallBytes bs
    bytesLen h1 (.small r) = bytesLen h2 (.heap p) ∧
    (∀ idx : Int, bytesGet h1 (.small r) idx = bytesGet h2 (.heap p) idx) ∧
    (∀ s e : Nat,
      (s ≤ e ∧ e ≤ bs.length → ∃ r' p' h2', bytesSlice h1 (.small r) s e = some (.small r', h1) ∧
        bytesSlice h2 (.heap p) s e = some (.heap p', h2') ∧
        bytesView h1 (.small r') = bytesView h2' (.heap p') ∧
        bytesView h1 (.small r') = some ((bs.drop s).take (e - s))) ∧
      (¬(s ≤ e ∧ e ≤ bs.length) →
        bytesSlice h1 (.small r) s e = none ∧ bytesSlice h2 (.heap p) s e = none)) ∧
    (∀ (h3 : BytesHeap) (v2 : BytesVal) (bs2 : List Nat),
      ((v2 = .small (packSmallBytes bs2) ∧ bs2.length ≤ SMALL_INLINE_CAP ∧ AllBytes bs2) ∨
       (∃ q, v2 = .heap q ∧ h3.readBytes q = some bs2)) →
      bytesEq h1 (.small r) h3 v2 = bytesEq h2 (.heap p) h3 v2 ∧
      bytesEq h1 (.small r) h3 v2 = decide (bs = bs2)) := by
  have hrt := packSmall_rt bs hlen hbs
  refine ⟨by simp only [bytesLen, hp, Option.map_some, hrt.2.1], ?_, ?_, ?_⟩
  · intro idx; simp only [bytesGet, SmallBytesReg.getReg, hp, hrt.2.1]
    refine Decidable.byCases (p := 0 ≤ idx) (fun hge => ?_)
      (fun hlt => by rw [ite_eq_right hlt, ite_eq_right (fun h => hlt h.1)])
    rw [ite_eq_left hge]; refine Decidable.byCases (p := idx < (bs.length : Int)) (fun hl => ?_)
      (fun hg => by rw [ite_eq_right (fun h => hg h.2), List.getElem?_eq_none (by omega)])
    have hn : idx.toNat < bs.length := by omega
    rw [ite_eq_left ⟨hge, hl⟩, List.getElem?_eq_getElem hn,
      (getRegByte_exact (packSmallBytes bs) idx.toNat (Nat.lt_of_lt_of_le hn hlen)).1,
      hrt.2.2.1, (extract_pack_nat bs hbs idx.toNat).1 hn]
  · intro s e; have hsl := sliceReg_exact bs hlen hbs s e
    refine ⟨fun hok => ?_, fun hb => ⟨by simp only [bytesSlice, hsl.2 hb, Option.map_none],
      by simp only [bytesSlice, hp, ite_eq_right hb]⟩⟩
    obtain ⟨hreg, hunp⟩ := hsl.1 hok; let sub := (bs.drop s).take (e - s)
    exact ⟨packSmallBytes sub, h2.objs.length, (h2.allocBytes sub).2,
      by simp only [bytesSlice, hreg, Option.map_some]; rfl,
      by simp only [bytesSlice, hp, ite_eq_left hok]; rfl,
      by simp only [bytesView, BytesHeap.readBytes, BytesHeap.allocBytes,
          List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero]
         exact congrArg some hunp, congrArg some hunp⟩
  · intro h3 v2 bs2 hv2; rcases hv2 with ⟨rfl, hl2, hb2⟩ | ⟨q, rfl, hq⟩
    · have hrt2 := packSmall_rt bs2 hl2 hb2; have hi := reg_eq_iff_bytes bs bs2 hlen hl2 hbs hb2
      have hd : decide (packSmallBytes bs = packSmallBytes bs2) = decide (bs = bs2) := by
        cases h0 : decide (bs = bs2) with
        | true => exact decide_eq_true (hi.mpr (of_decide_eq_true h0))
        | false => exact decide_eq_false (fun h => of_decide_eq_false h0 (hi.mp h))
      simp only [bytesEq, bytesView, hp, hrt2.2.2.2, hd, and_self]
    · simp only [bytesEq, bytesView, hp, hq, hrt.2.2.2, and_self]
/-- info: 'ZedVerify.SmallBytesMakeZeroAlloc.small_heap_equiv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.SmallBytesMakeZeroAlloc.small_heap_equiv

/-- Theorem 14: `len ≥ 15` falls back identically to heap `Bytes`, preserving exact bytes. -/
theorem fallback_ge15_ok (h : BytesHeap) (xs : List Int)
    (hlen : 15 ≤ xs.length) (hRange : ∀ x, x ∈ xs → 0 ≤ x ∧ x ≤ 255) :
    lowerBytesMake h xs = refBytesMake h xs ∧
    ∃ bs p h', validateBytes xs = some bs ∧ lowerBytesMake h xs = .ok (.heap p) h' ∧
      h'.readBytes p = some bs ∧ bs.map Int.ofNat = xs ∧ h'.allocs = h.allocs + 1 ∧
      (∀ q, q < h.objs.length → h'.readBytes q = h.readBytes q) := by
  obtain ⟨bs, hval⟩ := (validate_spec xs).2.1 hRange
  obtain ⟨hblen, _, hmap, _⟩ := (validate_spec xs).1 bs hval
  have hgt : ¬(bs.length ≤ SMALL_INLINE_CAP) := by unfold SMALL_INLINE_CAP; omega
  have hlow : lowerBytesMake h xs = .ok (.heap h.objs.length) (h.allocBytes bs).2 := by
    unfold lowerBytesMake; rw [hval]; dsimp only; rw [ite_eq_right hgt]; rfl
  exact ⟨hlow.trans (by unfold refBytesMake; rw [hval]; rfl : refBytesMake h xs = _).symm,
    bs, h.objs.length, (h.allocBytes bs).2, hval, hlow,
    by simp [BytesHeap.readBytes, BytesHeap.allocBytes], hmap, rfl,
    fun q hq => by simp [BytesHeap.readBytes, BytesHeap.allocBytes, List.getElem?_append_left hq]⟩
/-- info: 'ZedVerify.SmallBytesMakeZeroAlloc.fallback_ge15_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.SmallBytesMakeZeroAlloc.fallback_ge15_ok

/-- Theorem 15 (Total Equivalence): `lowerBytesMake` agrees with `refBytesMake` across all
    inputs on errors, view, `len`, `get`, prior handles, and uses `0` allocs for `len ≤ 14`. -/
theorem total_obs_equiv (h : BytesHeap) (xs : List Int) :
    (lowerBytesMake h xs = .err .outOfBounds h ∧ refBytesMake h xs = .err .outOfBounds h) ∨
    (∃ vL hL vR hR, lowerBytesMake h xs = .ok vL hL ∧ refBytesMake h xs = .ok vR hR ∧
      bytesView hL vL = bytesView hR vR ∧ bytesLen hL vL = bytesLen hR vR ∧
      (∀ idx : Int, bytesGet hL vL idx = bytesGet hR vR idx) ∧ hL.allocs ≤ hR.allocs ∧
      (xs.length ≤ SMALL_INLINE_CAP → hL = h) ∧
      (∀ q, q < h.objs.length → hL.readBytes q = h.readBytes q)) := by
  cases hval : validateBytes xs with
  | none => exact Or.inl ⟨by unfold lowerBytesMake; rw [hval], by unfold refBytesMake; rw [hval]⟩
  | some bs =>
      obtain ⟨hblen, hbs, _, hRange⟩ := (validate_spec xs).1 bs hval
      refine Decidable.byCases (p := xs.length ≤ SMALL_INLINE_CAP) (fun hle => ?_) (fun hgt => ?_)
      · obtain ⟨_, r, p, hRef, hval', hlow, href, rfl, _, _, hunp, hread, _, halloc⟩ :=
          inline_zero_alloc h xs hle hRange
        rw [hval] at hval'; injection hval' with hEq; subst hEq
        have hobs := small_heap_equiv h hRef p bs (hblen ▸ hle) hbs hread
        exact Or.inr ⟨.small (packSmallBytes bs), h, .heap p, hRef, hlow, href,
          by simp only [bytesView, hunp, hread], hobs.1, hobs.2.1, by omega, fun _ => rfl, fun _ _ => rfl⟩
      · obtain ⟨heq, _, p, h', _, hlow, _, _, _, hprev⟩ :=
          fallback_ge15_ok h xs (by unfold SMALL_INLINE_CAP at hgt; omega) hRange
        exact Or.inr ⟨.heap p, h', .heap p, h', hlow, heq.symm.trans hlow,
          rfl, rfl, fun _ => rfl, Nat.le_refl _, fun hle => False.elim (hgt hle), hprev⟩
/-- info: 'ZedVerify.SmallBytesMakeZeroAlloc.total_obs_equiv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.SmallBytesMakeZeroAlloc.total_obs_equiv

/-! ## Section 5: Fail-Closed Negative Controls -/

/-- Negative Control 1: Missing `len ≤ 14` cap on 15 bytes truncates byte 14 (`15 → 0`). -/
theorem neg_ctrl_len15_trunc :
    let h0 : BytesHeap := { objs := [], allocs := 0 }
    let xs : List Int := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]
    let bs : List Nat := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]
    let rB := packSmallBytes bs; let h1 : BytesHeap := { objs := [bs], allocs := 1 }
    buggyBytesMakeNoLenCap h0 xs = .ok (.small rB) h0 ∧ rB.decodeLen = 15 ∧
    rB.unpack = [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 0] ∧ rB.unpack ≠ bs ∧
    lowerBytesMake h0 xs = .ok (.heap 0) h1 ∧ h1.readBytes 0 = some bs := by decide
/-- info: 'ZedVerify.SmallBytesMakeZeroAlloc.neg_ctrl_len15_trunc' depends on axioms: [propext] -/
#guard_msgs in #print axioms ZedVerify.SmallBytesMakeZeroAlloc.neg_ctrl_len15_trunc

/-- Negative Control 2: Missing `len ≤ 14` cap on 16 bytes wraps 4-bit length (`16 % 16 = 0`). -/
theorem neg_ctrl_len16_wrap :
    let h0 : BytesHeap := { objs := [], allocs := 0 }
    let xs : List Int := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16]
    let bs : List Nat := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16]
    let rB := packSmallBytes bs; let h1 : BytesHeap := { objs := [bs], allocs := 1 }
    buggyBytesMakeNoLenCap h0 xs = .ok (.small rB) h0 ∧ rB.decodeLen = 0 ∧
    rB.unpack = [] ∧ rB.unpack ≠ bs ∧
    lowerBytesMake h0 xs = .ok (.heap 0) h1 ∧ h1.readBytes 0 = some bs := by decide
/-- info: 'ZedVerify.SmallBytesMakeZeroAlloc.neg_ctrl_len16_wrap' depends on axioms: [propext] -/
#guard_msgs in #print axioms ZedVerify.SmallBytesMakeZeroAlloc.neg_ctrl_len16_wrap

/-- Negative Control 3: Missing `[0, 255]` guard corrupts `-1 → 255` and `256,300 → 0,44`. -/
theorem neg_ctrl_no_range :
    let h0 : BytesHeap := { objs := [], allocs := 0 }
    let rN := packSmallBytes [255, 5]; let rO := packSmallBytes [0, 44]
    buggyBytesMakeNoRangeGuard h0 [-1, 5] = .ok (.small rN) h0 ∧ rN.unpack = [255, 5] ∧
    buggyBytesMakeNoRangeGuard h0 [256, 300] = .ok (.small rO) h0 ∧ rO.unpack = [0, 44] ∧
    lowerBytesMake h0 [-1, 5] = .err .outOfBounds h0 ∧ refBytesMake h0 [-1, 5] = .err .outOfBounds h0 ∧
    lowerBytesMake h0 [256, 300] = .err .outOfBounds h0 ∧
    refBytesMake h0 [256, 300] = .err .outOfBounds h0 := by decide
/-- info: 'ZedVerify.SmallBytesMakeZeroAlloc.neg_ctrl_no_range' does not depend on any axioms -/
#guard_msgs in #print axioms ZedVerify.SmallBytesMakeZeroAlloc.neg_ctrl_no_range

/-- Negative Control 4: Unmasked `256` overflows lane 0 into lane 1 (`[256, 0] ↦ [0, 1]`). -/
theorem neg_ctrl_unmasked :
    let h0 : BytesHeap := { objs := [], allocs := 0 }; let rB := packSmallBytes [256, 0]
    rB.decodeLen = 2 ∧ rB.getRegByte 0 = 0 ∧ rB.getRegByte 1 = 1 ∧
    rB.unpack = [0, 1] ∧ rB.unpack ≠ [256, 0] ∧
    lowerBytesMake h0 [256, 0] = .err .outOfBounds h0 ∧
    refBytesMake h0 [256, 0] = .err .outOfBounds h0 := by decide
/-- info: 'ZedVerify.SmallBytesMakeZeroAlloc.neg_ctrl_unmasked' does not depend on any axioms -/
#guard_msgs in #print axioms ZedVerify.SmallBytesMakeZeroAlloc.neg_ctrl_unmasked

end ZedVerify.SmallBytesMakeZeroAlloc
