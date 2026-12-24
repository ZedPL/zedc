/-
  ZedVerify.Ump8BytesMutUnique — Machine-checked zero-trust Lean 4 proofs (`--trust=0`)
  for ZedPL UMP-8 unique-owner in-place `Bytes` builder primitives:
    * `BytesWithCap`, `BytesPush`, `BytesPushU32Le`, `BytesPushU64Le`,
      `BytesSetAt`, `BytesShiftRange`, `BytesGetU32Le`, and `BytesGetU64Le`.
    * Little-endian `u32`/`u64` exact round-trips, buffer `wf` & `rc = 1` invariance,
      geometric capacity growth, bounds-checked `BytesSetAt`, overlap-safe
      `BytesShiftRange`, `rc > 1` alias isolation, and fail-closed negative controls.
  Lean 4 core only (`--trust=0 -DwarningAsError=true`).
-/

namespace ZedVerify.Ump8BytesMutUnique

/-! ## Section 1: Byte Buffer Model & Capacity Policy -/

/-- UMP-8 byte buffer with byte payload `data`, reserved capacity `cap`, and refcount `rc`. -/
structure BytesBuf where
  data : List Nat
  cap  : Nat
  rc   : Nat
  deriving DecidableEq, Repr

/-- Buffer well-formedness (`len ≤ cap` and every byte `< 256`), uniqueness (`rc = 1`), and capacity policy. -/
def wf (b : BytesBuf) : Prop := b.data.length ≤ b.cap ∧ ∀ x ∈ b.data, x < 256
def isUnique (b : BytesBuf) : Prop := b.rc = 1
def canMutateInPlace (b : BytesBuf) : Bool := b.rc == 1
def growCap (cap needed : Nat) : Nat := if needed ≤ cap then cap else max needed (2 * cap)

theorem growCap_bounds (cap needed : Nat) :
    needed ≤ growCap cap needed ∧ cap ≤ growCap cap needed ∧
    (needed ≤ cap → growCap cap needed = cap) := by
  unfold growCap
  refine Decidable.byCases (p := needed ≤ cap) (fun h => ?_) (fun h => ?_)
  · rw [ite_eq_left h]; exact ⟨h, Nat.le_refl _, fun _ => rfl⟩
  · rw [ite_eq_right h]; exact ⟨Nat.le_max_left _ _, by omega, fun h' => absurd h' h⟩

/-- info: 'ZedVerify.Ump8BytesMutUnique.growCap_bounds' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.Ump8BytesMutUnique.growCap_bounds

/-! ## Section 2: Little-Endian `u32` and `u64` Encoding & Decoding -/

/-- Encode the low 32 bits of `n` as 4 little-endian bytes. -/
def u32ToLeBytes (n : Nat) : List Nat :=
  [n % 256, (n / 256) % 256, (n / 65536) % 256, (n / 16777216) % 256]

/-- Decode a 4-byte little-endian list into an unsigned 32-bit `Nat`. -/
def leBytesToU32 : List Nat → Nat
  | [b0, b1, b2, b3] => b0 + b1 * 256 + b2 * 65536 + b3 * 16777216
  | _ => 0

/-- Encode the low 64 bits of `n` as 8 little-endian bytes. -/
def u64ToLeBytes (n : Nat) : List Nat :=
  [ n % 256, (n / 256) % 256, (n / 65536) % 256, (n / 16777216) % 256,
    (n / 4294967296) % 256, (n / 1099511627776) % 256,
    (n / 281474976710656) % 256, (n / 72057594037927936) % 256 ]

/-- Decode an 8-byte little-endian list into an unsigned 64-bit `Nat`. -/
def leBytesToU64 : List Nat → Nat
  | [b0, b1, b2, b3, b4, b5, b6, b7] =>
      b0 + b1 * 256 + b2 * 65536 + b3 * 16777216 +
      b4 * 4294967296 + b5 * 1099511627776 + b6 * 281474976710656 + b7 * 72057594037927936
  | _ => 0

/-- Theorem 1: Little-endian `u32` encode-decode exact round-trip modulo `2^32`. -/
theorem u32_le_roundtrip (n : Nat) : leBytesToU32 (u32ToLeBytes n) = n % 2 ^ 32 := by
  dsimp [leBytesToU32, u32ToLeBytes]; omega

/-- info: 'ZedVerify.Ump8BytesMutUnique.u32_le_roundtrip' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.Ump8BytesMutUnique.u32_le_roundtrip

/-- Little-endian `u64` encode-decode exact round-trip modulo `2^64`. -/
theorem u64_le_roundtrip (n : Nat) : leBytesToU64 (u64ToLeBytes n) = n % 2 ^ 64 := by
  dsimp [leBytesToU64, u64ToLeBytes]; omega

/-- info: 'ZedVerify.Ump8BytesMutUnique.u64_le_roundtrip' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.Ump8BytesMutUnique.u64_le_roundtrip

/-! ## Section 3: Unique-Owner In-Place `Bytes` Builder Primitives -/

/-- `BytesWithCap`: allocate an empty uniquely-owned (`rc = 1`) buffer of capacity `cap`. -/
def bytesWithCap (cap : Nat) : BytesBuf := { data := [], cap := cap, rc := 1 }

/-- Shared unique-owner append core: reuses/grows `cap` when `rc == 1`, else CoW-detaches. -/
def bytesAppend (b : BytesBuf) (extra : List Nat) : BytesBuf :=
  let needed := b.data.length + extra.length
  let newCap := if canMutateInPlace b then growCap b.cap needed else growCap 0 needed
  { data := b.data ++ extra, cap := newCap, rc := 1 }

/-- `BytesPush`, `BytesPushU32Le`, and `BytesPushU64Le` via shared unique-owner append core. -/
def bytesPush (b : BytesBuf) (x : Nat) : BytesBuf := bytesAppend b [x % 256]
def bytesPushU32Le (b : BytesBuf) (n : Nat) : BytesBuf := bytesAppend b (u32ToLeBytes n)
def bytesPushU64Le (b : BytesBuf) (n : Nat) : BytesBuf := bytesAppend b (u64ToLeBytes n)

/-- `BytesSetAt`: bounds-checked write of `val % 256` at `idx` (`none` if `idx ≥ len`). -/
def bytesSetAt (b : BytesBuf) (idx val : Nat) : Option BytesBuf :=
  if idx < b.data.length then
    let newCap := if canMutateInPlace b then b.cap else b.data.length
    some { data := b.data.set idx (val % 256), cap := newCap, rc := 1 }
  else none

/-- `BytesShiftRange`: bounds-checked overlap-safe copy of `count` bytes from `srcStart`
    to `dstStart` (`none` if either slice exceeds `b.data.length`). -/
def bytesShiftRange (b : BytesBuf) (srcStart dstStart count : Nat) : Option BytesBuf :=
  if srcStart + count ≤ b.data.length ∧ dstStart + count ≤ b.data.length then
    let moved := (b.data.drop srcStart).take count
    let shifted := b.data.take dstStart ++ moved ++ b.data.drop (dstStart + count)
    let newCap := if canMutateInPlace b then b.cap else b.data.length
    some { data := shifted, cap := newCap, rc := 1 }
  else none

/-- `BytesGetU32Le` and `BytesGetU64Le`: bounds-checked little-endian reads at byte offset `off`. -/
def bytesGetU32Le (b : BytesBuf) (off : Nat) : Option Nat :=
  if off + 4 ≤ b.data.length then some (leBytesToU32 ((b.data.drop off).take 4)) else none
def bytesGetU64Le (b : BytesBuf) (off : Nat) : Option Nat :=
  if off + 8 ≤ b.data.length then some (leBytesToU64 ((b.data.drop off).take 8)) else none

/-- `bytesWithCap` produces a well-formed, empty, uniquely-owned buffer of exact capacity `cap`. -/
theorem bytesWithCap_wf_and_unique (cap : Nat) :
    let b := bytesWithCap cap
    wf b ∧ isUnique b ∧ b.data.length = 0 ∧ b.cap = cap :=
  ⟨⟨Nat.zero_le cap, fun _ hx => by cases hx⟩, rfl, rfl, rfl⟩

/-- info: 'ZedVerify.Ump8BytesMutUnique.bytesWithCap_wf_and_unique' does not depend on any axioms -/
#guard_msgs in
#print axioms ZedVerify.Ump8BytesMutUnique.bytesWithCap_wf_and_unique

/-- Generic append invariant: appending valid bytes to a well-formed `rc = 1` buffer preserves
    `wf` and `rc = 1`, grows `cap` only if needed, and leaves the existing prefix untouched. -/
theorem bytesAppend_preserves_wf_and_unique (b : BytesBuf) (extra : List Nat)
    (hwf : wf b) (huniq : isUnique b) (hextra : ∀ y ∈ extra, y < 256) :
    let b' := bytesAppend b extra
    wf b' ∧ isUnique b' ∧ b'.data.length = b.data.length + extra.length ∧
    b.cap ≤ b'.cap ∧ (b.data.length + extra.length ≤ b.cap → b'.cap = b.cap) ∧
    b'.data.take b.data.length = b.data := by
  have hcan : canMutateInPlace b = true := by unfold canMutateInPlace; rw [huniq]; rfl
  have hgc := growCap_bounds b.cap (b.data.length + extra.length)
  have hlen : (b.data ++ extra).length = b.data.length + extra.length := List.length_append
  have hbytes : ∀ y ∈ b.data ++ extra, y < 256 := by
    intro y hy; rw [List.mem_append] at hy
    rcases hy with hy | hy
    · exact hwf.2 y hy
    · exact hextra y hy
  have htake : (b.data ++ extra).take b.data.length = b.data := by
    rw [List.take_append_of_le_length (Nat.le_refl _), List.take_length]
  dsimp only [bytesAppend]; rw [hcan, ite_eq_left rfl]
  exact ⟨⟨by rw [hlen]; exact hgc.1, hbytes⟩, rfl, hlen, hgc.2.1, hgc.2.2, htake⟩

/-- info: 'ZedVerify.Ump8BytesMutUnique.bytesAppend_preserves_wf_and_unique' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.Ump8BytesMutUnique.bytesAppend_preserves_wf_and_unique

/-- Theorem 2: `bytesPush` on a well-formed uniquely-owned buffer preserves `wf` and `rc = 1`,
    increments length by 1, retains/grows `cap`, leaves prefix untouched, and appends `x % 256`. -/
theorem bytesPush_preserves_wf_and_unique (b : BytesBuf) (x : Nat)
    (hwf : wf b) (huniq : isUnique b) :
    let b' := bytesPush b x
    wf b' ∧ isUnique b' ∧ b'.data.length = b.data.length + 1 ∧
    b.cap ≤ b'.cap ∧ (b.data.length + 1 ≤ b.cap → b'.cap = b.cap) ∧
    b'.data.take b.data.length = b.data ∧ b'.data[b.data.length]? = some (x % 256) := by
  have hx : ∀ y ∈ [x % 256], y < 256 := by intro y hy; rw [List.mem_singleton] at hy; omega
  have h := bytesAppend_preserves_wf_and_unique b [x % 256] hwf huniq hx
  have hget : (bytesPush b x).data[b.data.length]? = some (x % 256) := by
    dsimp only [bytesPush, bytesAppend]
    rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2, hget⟩

/-- info: 'ZedVerify.Ump8BytesMutUnique.bytesPush_preserves_wf_and_unique' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.Ump8BytesMutUnique.bytesPush_preserves_wf_and_unique

/-- `bytesPushU32Le` preserves `wf` and `rc = 1`, adds 4 bytes, and leaves prefix untouched. -/
theorem bytesPushU32Le_preserves_wf_and_unique (b : BytesBuf) (n : Nat)
    (hwf : wf b) (huniq : isUnique b) :
    let b' := bytesPushU32Le b n
    wf b' ∧ isUnique b' ∧ b'.data.length = b.data.length + 4 ∧
    b.cap ≤ b'.cap ∧ (b.data.length + 4 ≤ b.cap → b'.cap = b.cap) ∧
    b'.data.take b.data.length = b.data := by
  have hx : ∀ y ∈ u32ToLeBytes n, y < 256 := by
    intro y hy; simp only [u32ToLeBytes, List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl | rfl | rfl <;> omega
  exact bytesAppend_preserves_wf_and_unique b (u32ToLeBytes n) hwf huniq hx

/-- info: 'ZedVerify.Ump8BytesMutUnique.bytesPushU32Le_preserves_wf_and_unique' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.Ump8BytesMutUnique.bytesPushU32Le_preserves_wf_and_unique

/-- `bytesPushU64Le` preserves `wf` and `rc = 1`, adds 8 bytes, and leaves prefix untouched. -/
theorem bytesPushU64Le_preserves_wf_and_unique (b : BytesBuf) (n : Nat)
    (hwf : wf b) (huniq : isUnique b) :
    let b' := bytesPushU64Le b n
    wf b' ∧ isUnique b' ∧ b'.data.length = b.data.length + 8 ∧
    b.cap ≤ b'.cap ∧ (b.data.length + 8 ≤ b.cap → b'.cap = b.cap) ∧
    b'.data.take b.data.length = b.data := by
  have hx : ∀ y ∈ u64ToLeBytes n, y < 256 := by
    intro y hy; simp only [u64ToLeBytes, List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  exact bytesAppend_preserves_wf_and_unique b (u64ToLeBytes n) hwf huniq hx

/-- info: 'ZedVerify.Ump8BytesMutUnique.bytesPushU64Le_preserves_wf_and_unique' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.Ump8BytesMutUnique.bytesPushU64Le_preserves_wf_and_unique

/-- Theorem 3: Pushing `u32` at `off = b.data.length` then reading `bytesGetU32Le` at `off`
    returns `some (n % 2^32)`. -/
theorem bytesPushU32Le_roundtrip_get (b : BytesBuf) (n : Nat) :
    bytesGetU32Le (bytesPushU32Le b n) b.data.length = some (n % 2 ^ 32) := by
  have hu : (u32ToLeBytes n).length = 4 := rfl
  have hlen : (bytesPushU32Le b n).data.length = b.data.length + 4 := by
    simp [bytesPushU32Le, bytesAppend, hu]
  have hdrop : (b.data ++ u32ToLeBytes n).drop b.data.length = u32ToLeBytes n := by
    rw [List.drop_append_of_le_length (Nat.le_refl _), List.drop_length, List.nil_append]
  have htake : (u32ToLeBytes n).take 4 = u32ToLeBytes n := by rw [← hu, List.take_length]
  unfold bytesGetU32Le; rw [hlen]
  simp only [Nat.le_refl, ↓reduceIte, bytesPushU32Le, bytesAppend, hdrop, htake, u32_le_roundtrip]

/-- info: 'ZedVerify.Ump8BytesMutUnique.bytesPushU32Le_roundtrip_get' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.Ump8BytesMutUnique.bytesPushU32Le_roundtrip_get

/-- Pushing `u64` at `off = b.data.length` then reading `bytesGetU64Le` at `off` returns `n % 2^64`. -/
theorem bytesPushU64Le_roundtrip_get (b : BytesBuf) (n : Nat) :
    bytesGetU64Le (bytesPushU64Le b n) b.data.length = some (n % 2 ^ 64) := by
  have hu : (u64ToLeBytes n).length = 8 := rfl
  have hlen : (bytesPushU64Le b n).data.length = b.data.length + 8 := by
    simp [bytesPushU64Le, bytesAppend, hu]
  have hdrop : (b.data ++ u64ToLeBytes n).drop b.data.length = u64ToLeBytes n := by
    rw [List.drop_append_of_le_length (Nat.le_refl _), List.drop_length, List.nil_append]
  have htake : (u64ToLeBytes n).take 8 = u64ToLeBytes n := by rw [← hu, List.take_length]
  unfold bytesGetU64Le; rw [hlen]
  simp only [Nat.le_refl, ↓reduceIte, bytesPushU64Le, bytesAppend, hdrop, htake, u64_le_roundtrip]

/-- info: 'ZedVerify.Ump8BytesMutUnique.bytesPushU64Le_roundtrip_get' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.Ump8BytesMutUnique.bytesPushU64Le_roundtrip_get

/-- Appending a `u32` preserves every earlier `bytesGetU32Le` read at `off + 4 ≤ b.data.length`. -/
theorem bytesPushU32Le_preserves_prior_get (b : BytesBuf) (n off : Nat)
    (hoff : off + 4 ≤ b.data.length) :
    bytesGetU32Le (bytesPushU32Le b n) off = bytesGetU32Le b off := by
  have hlen : (b.data ++ u32ToLeBytes n).length = b.data.length + 4 := by rw [List.length_append]; rfl
  have hle' : off + 4 ≤ (b.data ++ u32ToLeBytes n).length := by omega
  have hslice : ((b.data ++ u32ToLeBytes n).drop off).take 4 = (b.data.drop off).take 4 := by
    rw [List.drop_append_of_le_length (by omega), List.take_append_of_le_length]
    rw [List.length_drop]; omega
  simp only [bytesGetU32Le, bytesPushU32Le, bytesAppend, hle', hoff, ↓reduceIte, hslice]

/-- info: 'ZedVerify.Ump8BytesMutUnique.bytesPushU32Le_preserves_prior_get' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.Ump8BytesMutUnique.bytesPushU32Le_preserves_prior_get

/-! ## Section 4: Bounds-Checked `BytesSetAt` and Overlap-Safe `BytesShiftRange` -/

/-- Theorem 4a: In-bounds `bytesSetAt` succeeds, preserves length and `wf`, yields `rc = 1`,
    preserves `cap` when uniquely owned, writes `val % 256` at `idx`, and leaves other bytes intact. -/
theorem bytesSetAt_in_bounds_preserves_len_and_wf (b : BytesBuf) (idx val : Nat)
    (hwf : wf b) (hidx : idx < b.data.length) :
    ∃ b', bytesSetAt b idx val = some b' ∧ b'.data.length = b.data.length ∧ wf b' ∧ isUnique b' ∧
      (isUnique b → b'.cap = b.cap) ∧ b'.data[idx]? = some (val % 256) ∧
      (∀ j, j ≠ idx → b'.data[j]? = b.data[j]?) := by
  let newCap := if canMutateInPlace b then b.cap else b.data.length
  let b' : BytesBuf := { data := b.data.set idx (val % 256), cap := newCap, rc := 1 }
  have hlen : b'.data.length = b.data.length := List.length_set
  have hcap : b'.data.length ≤ b'.cap := by
    rw [hlen]; dsimp only [b', newCap]
    cases canMutateInPlace b
    · rw [ite_eq_right (by decide)]; exact Nat.le_refl _
    · rw [ite_eq_left rfl]; exact hwf.1
  have hbytes : ∀ y ∈ b'.data, y < 256 := by
    intro y hy; rw [List.mem_iff_getElem?] at hy; rcases hy with ⟨j, hj⟩
    refine Decidable.byCases (p := j = idx) (fun heq => ?_) (fun hne => ?_)
    · subst heq; rw [List.getElem?_set_self hidx] at hj; injection hj with he; omega
    · rw [List.getElem?_set_ne (Ne.symm hne)] at hj
      exact hwf.2 y (List.mem_iff_getElem?.mpr ⟨j, hj⟩)
  refine ⟨b', by unfold bytesSetAt; rw [ite_eq_left hidx], hlen, ⟨hcap, hbytes⟩, rfl, ?_,
    List.getElem?_set_self hidx, fun j hne => List.getElem?_set_ne (Ne.symm hne)⟩
  intro huniq
  have hcan : canMutateInPlace b = true := by unfold canMutateInPlace; rw [huniq]; rfl
  dsimp only [b', newCap]; rw [hcan, ite_eq_left rfl]

/-- info: 'ZedVerify.Ump8BytesMutUnique.bytesSetAt_in_bounds_preserves_len_and_wf' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.Ump8BytesMutUnique.bytesSetAt_in_bounds_preserves_len_and_wf

/-- Out-of-bounds `bytesSetAt` fails closed with `none` (`#outOfBounds`). -/
theorem bytesSetAt_oob_none (b : BytesBuf) (idx val : Nat) (hoob : b.data.length ≤ idx) :
    bytesSetAt b idx val = none := by
  unfold bytesSetAt; rw [ite_eq_right (by omega)]

/-- info: 'ZedVerify.Ump8BytesMutUnique.bytesSetAt_oob_none' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.Ump8BytesMutUnique.bytesSetAt_oob_none

/-- Theorem 4b: In-bounds `bytesShiftRange` preserves exact length and `wf`, yields `rc = 1`,
    preserves `cap` when uniquely owned, copies `[srcStart, srcStart + count)` to
    `[dstStart, dstStart + count)` safely under overlap, and leaves prefix & suffix untouched. -/
theorem bytesShiftRange_preserves_wf (b : BytesBuf) (srcStart dstStart count : Nat)
    (hwf : wf b) (hsrc : srcStart + count ≤ b.data.length) (hdst : dstStart + count ≤ b.data.length) :
    ∃ b', bytesShiftRange b srcStart dstStart count = some b' ∧ b'.data.length = b.data.length ∧
      wf b' ∧ isUnique b' ∧ (isUnique b → b'.cap = b.cap) ∧
      (b'.data.drop dstStart).take count = (b.data.drop srcStart).take count ∧
      b'.data.take dstStart = b.data.take dstStart ∧
      b'.data.drop (dstStart + count) = b.data.drop (dstStart + count) := by
  let moved := (b.data.drop srcStart).take count
  let shifted := b.data.take dstStart ++ moved ++ b.data.drop (dstStart + count)
  let newCap := if canMutateInPlace b then b.cap else b.data.length
  let b' : BytesBuf := { data := shifted, cap := newCap, rc := 1 }
  have hlen_pref : (b.data.take dstStart).length = dstStart := by rw [List.length_take]; omega
  have hlen_moved : moved.length = count := by simp only [moved, List.length_take, List.length_drop]; omega
  have hlen : b'.data.length = b.data.length := by
    simp only [b', shifted, List.length_append, hlen_pref, hlen_moved, List.length_drop]; omega
  have hcap : b'.data.length ≤ b'.cap := by
    rw [hlen]; dsimp only [b', newCap]
    cases canMutateInPlace b
    · rw [ite_eq_right (by decide)]; exact Nat.le_refl _
    · rw [ite_eq_left rfl]; exact hwf.1
  have hbytes : ∀ y ∈ b'.data, y < 256 := by
    intro y hy; simp only [b', shifted, List.mem_append] at hy
    rcases hy with (hy | hy) | hy
    · exact hwf.2 y (List.mem_of_mem_take hy)
    · exact hwf.2 y (List.mem_of_mem_drop (List.mem_of_mem_take hy))
    · exact hwf.2 y (List.mem_of_mem_drop hy)
  have hmoved_eq : (b'.data.drop dstStart).take count = moved := by
    dsimp only [b', shifted]
    rw [List.append_assoc, List.drop_append_of_le_length (by omega),
      List.drop_eq_nil_of_le (by omega), List.nil_append,
      List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
  have hpref_eq : b'.data.take dstStart = b.data.take dstStart := by
    dsimp only [b', shifted]
    rw [List.append_assoc, List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
  have hsuf_eq : b'.data.drop (dstStart + count) = b.data.drop (dstStart + count) := by
    dsimp only [b', shifted]
    have hlen_pm : (b.data.take dstStart ++ moved).length = dstStart + count := by
      rw [List.length_append, hlen_pref, hlen_moved]
    rw [List.drop_append_of_le_length (by omega), List.drop_eq_nil_of_le (by omega), List.nil_append]
  refine ⟨b', by unfold bytesShiftRange; rw [ite_eq_left ⟨hsrc, hdst⟩],
    hlen, ⟨hcap, hbytes⟩, rfl, ?_, hmoved_eq, hpref_eq, hsuf_eq⟩
  intro huniq
  have hcan : canMutateInPlace b = true := by unfold canMutateInPlace; rw [huniq]; rfl
  dsimp only [b', newCap]; rw [hcan, ite_eq_left rfl]

/-- info: 'ZedVerify.Ump8BytesMutUnique.bytesShiftRange_preserves_wf' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.Ump8BytesMutUnique.bytesShiftRange_preserves_wf

/-- Out-of-bounds `bytesShiftRange` fails closed with `none` (`#outOfBounds`). -/
theorem bytesShiftRange_oob_none (b : BytesBuf) (srcStart dstStart count : Nat)
    (hoob : b.data.length < srcStart + count ∨ b.data.length < dstStart + count) :
    bytesShiftRange b srcStart dstStart count = none := by
  unfold bytesShiftRange; rw [ite_eq_right (by omega)]

/-- info: 'ZedVerify.Ump8BytesMutUnique.bytesShiftRange_oob_none' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.Ump8BytesMutUnique.bytesShiftRange_oob_none

/-! ## Section 5: Alias Isolation & Fail-Closed Negative Controls -/

/-- Heap buffer slot paired with the immutable snapshot observed by any aliased live holder. -/
structure AliasedBuf where
  slot      : BytesBuf
  aliasSnap : List Nat
  deriving DecidableEq, Repr

/-- Alias isolation invariant: while shared (`rc > 1`), `slot.data` must equal `aliasSnap`. -/
def aliasIntact (ab : AliasedBuf) : Prop := ab.slot.rc > 1 → ab.slot.data = ab.aliasSnap

/-- Guarded `BytesSetAt` heap transition: mutates in place ONLY when `rc == 1`, else CoW-detaches. -/
def guardedSetAtStep (ab : AliasedBuf) (idx val : Nat) : Option (AliasedBuf × BytesBuf) :=
  if idx < ab.slot.data.length then
    if canMutateInPlace ab.slot then
      let u : BytesBuf := { data := ab.slot.data.set idx (val % 256), cap := ab.slot.cap, rc := ab.slot.rc }
      some ({ slot := u, aliasSnap := ab.aliasSnap }, u)
    else
      some (ab, { data := ab.slot.data.set idx (val % 256), cap := ab.slot.data.length, rc := 1 })
  else none

/-- Broken transition (negative control): drops the `rc == 1` guard and mutates `slot` in place. -/
def unguardedSetAtStep (ab : AliasedBuf) (idx val : Nat) : Option (AliasedBuf × BytesBuf) :=
  if idx < ab.slot.data.length then
    let m : BytesBuf := { data := ab.slot.data.set idx (val % 256), cap := ab.slot.cap, rc := ab.slot.rc }
    some ({ slot := m, aliasSnap := ab.aliasSnap }, m)
  else none

/-- Broken `BytesSetAt` (negative control): relaxes `idx < data.length` to `idx < cap`. -/
def unguardedCapSetAt (b : BytesBuf) (idx val : Nat) : Option BytesBuf :=
  if idx < b.cap then some { data := b.data.set idx (val % 256), cap := b.cap, rc := b.rc } else none

/-- Guarded `BytesSetAt` preserves `aliasIntact`, yields a well-formed `rc = 1` result,
    and never corrupts a shared (`rc > 1`) alias snapshot. -/
theorem guardedSetAtStep_preserves_aliasIntact (ab ab' : AliasedBuf) (res : BytesBuf)
    (idx val : Nat) (hwf : wf ab.slot) (hiso : aliasIntact ab)
    (hstep : guardedSetAtStep ab idx val = some (ab', res)) :
    aliasIntact ab' ∧ wf res ∧ isUnique res := by
  unfold guardedSetAtStep at hstep
  refine Decidable.byCases (p := idx < ab.slot.data.length) (fun hidx => ?_) (fun hidx => ?_)
  · rw [ite_eq_left hidx] at hstep
    rcases bytesSetAt_in_bounds_preserves_len_and_wf ab.slot idx val hwf hidx
      with ⟨b', hsome, _, hwf', huniq', _, _, _⟩
    unfold bytesSetAt at hsome; rw [ite_eq_left hidx] at hsome
    cases hcan : canMutateInPlace ab.slot
    · rw [hcan, ite_eq_right (by decide)] at hstep hsome
      injection hstep with hpair; injection hpair with h1 h2; injection hsome with hb
      subst h1; subst h2; exact ⟨hiso, hb ▸ hwf', hb ▸ huniq'⟩
    · rw [hcan, ite_eq_left rfl] at hstep hsome
      injection hstep with hpair; injection hpair with h1 h2; injection hsome with hb
      have hrc1 : ab.slot.rc = 1 := Nat.eq_of_beq_eq_true hcan
      have hres_eq : res = b' := by rw [← h2, ← hb, hrc1]
      refine ⟨?_, hres_eq ▸ hwf', hres_eq ▸ huniq'⟩
      intro hgt; rw [← h1] at hgt; dsimp only at hgt; omega
  · rw [ite_eq_right hidx] at hstep; cases hstep

/-- info: 'ZedVerify.Ump8BytesMutUnique.guardedSetAtStep_preserves_aliasIntact' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.Ump8BytesMutUnique.guardedSetAtStep_preserves_aliasIntact

/-- Negative Control 1: On a shared buffer (`rc = 2`), guarded `guardedSetAtStep` preserves
    alias snapshot `[10, 20]` and returns detached `[99, 20]`, whereas dropping `rc == 1`
    (`unguardedSetAtStep`) mutates the shared slot in place, breaking `aliasIntact`. -/
theorem neg_ctrl_shared_rc_inplace_mut_unsound :
    let shared : AliasedBuf := { slot := { data := [10, 20], cap := 4, rc := 2 }, aliasSnap := [10, 20] }
    wf shared.slot ∧ aliasIntact shared ∧
    (∃ ab_ok res_ok, guardedSetAtStep shared 0 99 = some (ab_ok, res_ok) ∧
      aliasIntact ab_ok ∧ ab_ok.slot.data = [10, 20] ∧ res_ok.data = [99, 20] ∧ isUnique res_ok) ∧
    (∃ ab_bad res_bad, unguardedSetAtStep shared 0 99 = some (ab_bad, res_bad) ∧
      ¬ aliasIntact ab_bad ∧ ab_bad.slot.data ≠ ab_bad.aliasSnap) := by
  refine ⟨⟨by decide, ?_⟩, fun _ => rfl, ?_, ?_⟩
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> omega
  · exact ⟨{ slot := { data := [10, 20], cap := 4, rc := 2 }, aliasSnap := [10, 20] },
      { data := [99, 20], cap := 2, rc := 1 }, by decide, fun _ => rfl, rfl, rfl, rfl⟩
  · refine ⟨{ slot := { data := [99, 20], cap := 4, rc := 2 }, aliasSnap := [10, 20] },
      { data := [99, 20], cap := 4, rc := 2 }, by decide, ?_, by decide⟩
    intro h; exact (by decide : [99, 20] ≠ [10, 20]) (h (by decide))

/-- info: 'ZedVerify.Ump8BytesMutUnique.neg_ctrl_shared_rc_inplace_mut_unsound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.Ump8BytesMutUnique.neg_ctrl_shared_rc_inplace_mut_unsound

/-- Negative Control 2: Out-of-bounds `bytesSetAt` fails closed (`none`) even when `idx < cap`,
    whereas relaxing the guard to `idx < cap` (`unguardedCapSetAt`) falsely succeeds on OOB
    index `2` while violating the write postcondition (`data[2]? = none ≠ some 42`). -/
theorem neg_ctrl_oob_setAt_rejected :
    let b : BytesBuf := { data := [7, 8], cap := 8, rc := 1 }
    wf b ∧ isUnique b ∧ 2 < b.cap ∧
    bytesSetAt b 2 42 = none ∧ bytesSetAt b 5 42 = none ∧
    (∃ b_bad, unguardedCapSetAt b 2 42 = some b_bad ∧ b_bad.data[2]? ≠ some 42) := by
  refine ⟨⟨by decide, ?_⟩, rfl, by decide, by decide, by decide, ?_⟩
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> omega
  · exact ⟨{ data := [7, 8], cap := 8, rc := 1 }, by decide, by decide⟩

/-- info: 'ZedVerify.Ump8BytesMutUnique.neg_ctrl_oob_setAt_rejected' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.Ump8BytesMutUnique.neg_ctrl_oob_setAt_rejected

/-- Negative Control 3: Out-of-bounds `bytesShiftRange` and `bytesGetU32Le` fail closed (`none`)
    even when `cap` exceeds the requested end offset. -/
theorem neg_ctrl_oob_shiftRange_and_getU32Le_rejected :
    let b : BytesBuf := { data := [1, 2, 3], cap := 8, rc := 1 }
    wf b ∧ 4 ≤ b.cap ∧
    bytesShiftRange b 1 2 2 = none ∧ bytesShiftRange b 2 0 2 = none ∧
    bytesGetU32Le b 0 = none := by
  refine ⟨⟨by decide, ?_⟩, by decide, by decide, by decide, by decide⟩
  intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl <;> omega

/-- info: 'ZedVerify.Ump8BytesMutUnique.neg_ctrl_oob_shiftRange_and_getU32Le_rejected' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.Ump8BytesMutUnique.neg_ctrl_oob_shiftRange_and_getU32Le_rejected

end ZedVerify.Ump8BytesMutUnique
