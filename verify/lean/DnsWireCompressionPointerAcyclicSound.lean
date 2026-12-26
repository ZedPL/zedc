/-
  Wave w90 — Formal Zero-Trust Lean 4.36 Soundness Proof
  Repository: ZedPL/zedc
  Module: verify/lean/DnsWireCompressionPointerAcyclicSound.lean

  CLAUDE_AUDIT Z21 — RFC 1035 DNS Wire-Format Label Encoding & Compression Pointer
  Acyclicity Soundness:
  Formalizes and machine-proves in pure Lean 4.36 (Init only, zero Mathlib, fully
  machine-checked, zero trust assumptions):

    1. RFC 1035 Constants & Wire Tag Partition:
       Exact protocol bounds (`DNS_HDR_LEN = 12`, `DNS_MAX_LABEL_LEN = 63`,
       `DNS_MAX_NAME_LEN = 255`, `DNS_MAX_PTR_HOPS = 128`, `DNS_PTR_MASK = 0xC0`,
       `DNS_PTR_MAX_OFF = 16383`, `DNS_MAX_PACKET_LEN = 65535`), mutually exclusive
       byte-tag classification (root / label / reserved / pointer), and exact 14-bit
       compression pointer encode/decode bijection.
    2. RFC 1035 Label & FQDN Wire Encoding:
       Executable uncompressed encoder (`encodeFqdnUncompressed`), exact wire-length
       invariant, 127-label upper bound for every valid FQDN, byte-range preservation,
       and strict injectivity on valid FQDNs.
    3. Fail-Closed Wire Name Decoder & Strict Backward-Pointer Acyclicity:
       Executable fail-closed decoder (`decodeWalkFuel` / `decodeName`) matching
       `zed/lib/net/dns_wire_packet_helpers.zed` (`dwp_decode_name_walk`):
         - Strict acyclicity of backward-only pointer graphs (`¬ PtrReachPlus wire p p`)
           and bounded pure pointer chain length (`k ≤ p - DNS_HDR_LEN`).
         - Total termination WITHOUT any hop cap via explicit Nat ranking function
           `decodeRank wireLen wl pos = (DNS_MAX_NAME_LEN + 1 - wl) * (wireLen + 1) + pos`
           (`decodeWalkWF`), proving backward-only pointers + RFC 1035 255-byte limit
           guarantee termination on all inputs.
         - Strict 256-step bound (`remSteps 0 0 = 256`) and fuel-independence theorem
           for `decodeWalkFuel` with the Z21 `DNS_MAX_PTR_HOPS = 128` guard.
         - Prefix-invariance (append-only Frame Lemma), general parameter-shifting
           lemma, and frozen `nextOffset` invariant after the first pointer jump.
    4. Uncompressed & Suffix-Compressed Lossless Round-Trip Soundness:
       - Uncompressed encode/decode exact lossless round-trip with `ptrHops = 0`.
       - Exact-case and case-insensitive (RFC 1035 §2.3.3 / §4.1.4) suffix-compression
         encoders (`encodeNameCompressed`, `encodeNameCompressedCI`), inductive
         dictionary soundness invariants (`DictSound`, `DictSoundCI`), proof that
         compressed names traverse at most `fqdn.length ≤ 127 < 128` pointer hops,
         and lossless multi-name packet round-trip soundness.
    5. Concrete Negative-Control Refutation Theorems (6 `¬ ...` theorems) proving
       buggy decoder variants (allowing self-pointers, forward pointers, header
       pointers, >255-byte names, reserved tags, or mutable post-jump `nextOffset`)
       violate termination or fail-closed soundness.
    6. Executable `rfl`/`decide` Witnesses (8 witnesses) & Zero-Trust Kernel Axiom
       Audits (`#guard_msgs in #print axioms`).

  Verify:
    lean --trust=0 -DwarningAsError=true verify/lean/DnsWireCompressionPointerAcyclicSound.lean
-/

namespace ZedVerify.DnsWireCompressionPointerAcyclicSound

/-! ## Section 1: RFC 1035 Protocol Constants & Wire Byte Primitives -/

/-- Fixed RFC 1035 DNS wire header length in bytes (`12`). -/
def DNS_HDR_LEN : Nat := 12

/-- Maximum RFC 1035 single domain label length in octets (`63`). -/
def DNS_MAX_LABEL_LEN : Nat := 63

/-- Maximum RFC 1035 expanded wire domain-name length in octets (`255`). -/
def DNS_MAX_NAME_LEN : Nat := 255

/-- Maximum compression pointer hops allowed while decoding a single name (`128`). -/
def DNS_MAX_PTR_HOPS : Nat := 128

/-- RFC 1035 §4.1.4 compression pointer high-bits mask (`0xC0 = 192`). -/
def DNS_PTR_MASK : Nat := 192

/-- Maximum 14-bit RFC 1035 compression pointer offset (`0x3FFF = 16383`). -/
def DNS_PTR_MAX_OFF : Nat := 16383

/-- Maximum RFC 1035 / TCP DNS wire packet length in bytes (`65535`). -/
def DNS_MAX_PACKET_LEN : Nat := 65535

/-- Fuel budget proven strictly sufficient for any bounded RFC 1035 name walk (`256`). -/
def DNS_WALK_FUEL : Nat := 256

/-- Returns `true` iff byte `b` is the RFC 1035 root terminator (`0x00`). -/
def isRootTag (b : Nat) : Bool := b == 0

/-- Returns `true` iff byte `b` is a valid regular label length (`1..63`). -/
def isLabelTag (b : Nat) : Bool := decide (1 ≤ b ∧ b ≤ DNS_MAX_LABEL_LEN)

/-- Returns `true` iff byte `b` is a reserved/extended label tag (`64..191`). -/
def isReservedTag (b : Nat) : Bool := decide (DNS_MAX_LABEL_LEN < b ∧ b < DNS_PTR_MASK)

/-- Returns `true` iff byte `b` is an RFC 1035 §4.1.4 compression pointer prefix (`192..255`). -/
def isPtrTag (b : Nat) : Bool := decide (DNS_PTR_MASK ≤ b ∧ b < 256)

/-- Encodes a 14-bit compression pointer offset `off ≤ 16383` into 2 big-endian wire octets. -/
def encodePtrBytes (off : Nat) : List Nat :=
  [DNS_PTR_MASK + off / 256, off % 256]

/-- Decodes a 14-bit compression pointer offset from 2 big-endian wire octets `hi`, `lo`. -/
def decodePtrOffset (hi lo : Nat) : Nat :=
  (hi % 64) * 256 + (lo % 256)

/-- Theorem 1: Every wire octet `b < 256` falls into a unique, mutually exclusive tag class. -/
theorem tag_partition_exact (b : Nat) (hb : b < 256) :
    (isRootTag b = true ∧ isLabelTag b = false ∧ isReservedTag b = false ∧ isPtrTag b = false) ∨
    (isRootTag b = false ∧ isLabelTag b = true ∧ isReservedTag b = false ∧ isPtrTag b = false) ∨
    (isRootTag b = false ∧ isLabelTag b = false ∧ isReservedTag b = true ∧ isPtrTag b = false) ∨
    (isRootTag b = false ∧ isLabelTag b = false ∧ isReservedTag b = false ∧ isPtrTag b = true) := by
  unfold isRootTag isLabelTag isReservedTag isPtrTag DNS_MAX_LABEL_LEN DNS_PTR_MASK
  simp only [beq_iff_eq, beq_eq_false_iff_ne, decide_eq_true_eq, decide_eq_false_iff_not]
  omega

/-- Theorem 2: Encoding a valid 14-bit pointer offset produces a valid pointer tag byte and byte `< 256`. -/
theorem encodePtrBytes_valid (off : Nat) (h : off ≤ DNS_PTR_MAX_OFF) :
    isPtrTag (DNS_PTR_MASK + off / 256) = true ∧ off % 256 < 256 := by
  unfold isPtrTag DNS_PTR_MASK DNS_PTR_MAX_OFF at *
  simp only [decide_eq_true_eq]
  omega

/-- Theorem 3: Exact 14-bit compression pointer encode/decode round-trip bijection. -/
theorem decodePtrOffset_encodePtrBytes (off : Nat) (h : off ≤ DNS_PTR_MAX_OFF) :
    decodePtrOffset (DNS_PTR_MASK + off / 256) (off % 256) = off := by
  simp only [decodePtrOffset, DNS_PTR_MASK, DNS_PTR_MAX_OFF] at *
  omega

/-- Theorem 4: Decoded compression pointer offset is always strictly within 14-bit range (`≤ 16383`). -/
theorem decodePtrOffset_le_max (hi lo : Nat) :
    decodePtrOffset hi lo ≤ DNS_PTR_MAX_OFF := by
  simp only [decodePtrOffset, DNS_PTR_MAX_OFF]
  omega

/-- Theorem 5: Encoded pointer always occupies exactly 2 wire bytes. -/
theorem encodePtrBytes_length (off : Nat) : (encodePtrBytes off).length = 2 := rfl

/-! ## Section 2: RFC 1035 Labels, FQDNs, Wire Length & Uncompressed Encoding -/

/-- A DNS wire label represented as a list of octets. -/
abbrev Label := List Nat

/-- A DNS fully-qualified domain name represented as a list of labels (`[]` = root `"."`). -/
abbrev Fqdn := List Label

/-- A valid RFC 1035 label has length in `1..63` and all octets `< 256`. -/
def ValidLabel (l : Label) : Prop :=
  1 ≤ l.length ∧ l.length ≤ DNS_MAX_LABEL_LEN ∧ ∀ b ∈ l, b < 256

/-- Expanded RFC 1035 wire length of an FQDN (including the terminating `0x00` root byte). -/
def fqdnWireLen : Fqdn → Nat
  | [] => 1
  | l :: rest => 1 + l.length + fqdnWireLen rest

/-- A valid RFC 1035 FQDN has all labels valid and total wire length `≤ 255`. -/
def ValidFqdn (fqdn : Fqdn) : Prop :=
  (∀ l ∈ fqdn, ValidLabel l) ∧ fqdnWireLen fqdn ≤ DNS_MAX_NAME_LEN

/-- Encodes a single label as length-prefixed octets. -/
def encodeLabel (l : Label) : List Nat :=
  l.length :: l

/-- Encodes an FQDN into uncompressed RFC 1035 wire format terminated by `0x00`. -/
def encodeFqdnUncompressed : Fqdn → List Nat
  | [] => [0]
  | l :: rest => encodeLabel l ++ encodeFqdnUncompressed rest

/-- Theorem 6: Uncompressed wire encoding length equals `fqdnWireLen`. -/
theorem encodeFqdnUncompressed_length (fqdn : Fqdn) :
    (encodeFqdnUncompressed fqdn).length = fqdnWireLen fqdn := by
  induction fqdn with
  | nil => rfl
  | cons l rest ih =>
    simp only [encodeFqdnUncompressed, encodeLabel, fqdnWireLen, List.length_append,
      List.length_cons, ih]
    omega

/-- Theorem 7: Every FQDN has wire length at least `1` (the root `0x00` terminator). -/
theorem fqdnWireLen_pos (fqdn : Fqdn) : 1 ≤ fqdnWireLen fqdn := by
  induction fqdn with
  | nil => simp [fqdnWireLen]
  | cons l rest ih => simp only [fqdnWireLen]; omega

/-- Helper: Each valid label contributes at least 2 wire octets, so `2 * len + 1 ≤ fqdnWireLen`. -/
theorem fqdnWireLen_ge_two_mul_length (fqdn : Fqdn) (h : ∀ l ∈ fqdn, ValidLabel l) :
    2 * fqdn.length + 1 ≤ fqdnWireLen fqdn := by
  induction fqdn with
  | nil => simp [fqdnWireLen]
  | cons l rest ih =>
    have hl : ValidLabel l := h l (List.mem_cons_self ..)
    have hrest : ∀ x ∈ rest, ValidLabel x := fun x hx => h x (List.mem_cons_of_mem _ hx)
    have h1 := ih hrest
    simp only [fqdnWireLen, List.length_cons]
    have hlen : 1 ≤ l.length := hl.1
    omega

/-- Theorem 8: Every valid RFC 1035 FQDN has at most `127` labels (`2 * 127 + 1 = 255`). -/
theorem validFqdn_length_le_127 (fqdn : Fqdn) (h : ValidFqdn fqdn) :
    fqdn.length ≤ 127 := by
  have h1 := fqdnWireLen_ge_two_mul_length fqdn h.1
  have h2 : fqdnWireLen fqdn ≤ 255 := h.2
  omega

/-- Theorem 9: Tail of a valid FQDN is also a valid FQDN. -/
theorem validFqdn_cons_elim (l : Label) (rest : Fqdn) (h : ValidFqdn (l :: rest)) :
    ValidLabel l ∧ ValidFqdn rest := by
  refine ⟨h.1 l (List.mem_cons_self ..), ?_, ?_⟩
  · intro x hx
    exact h.1 x (List.mem_cons_of_mem _ hx)
  · have h2 := h.2
    simp only [fqdnWireLen] at h2
    omega

/-- Theorem 10: Every byte emitted by `encodeFqdnUncompressed` on a valid FQDN is `< 256`. -/
theorem encodeFqdnUncompressed_bytes_lt_256 (fqdn : Fqdn) (h : ValidFqdn fqdn) :
    ∀ b ∈ encodeFqdnUncompressed fqdn, b < 256 := by
  induction fqdn with
  | nil =>
    intro b hb
    simp [encodeFqdnUncompressed] at hb
    omega
  | cons l rest ih =>
    have ⟨hl, hrest⟩ := validFqdn_cons_elim l rest h
    intro b hb
    simp only [encodeFqdnUncompressed, encodeLabel, List.mem_append, List.mem_cons] at hb
    rcases hb with (rfl | hb) | hb
    · have := hl.2.1; simp [DNS_MAX_LABEL_LEN] at this; omega
    · exact hl.2.2 b hb
    · exact ih hrest b hb

/-- Helper: Extracting a list prefix of exact length from `a ++ b`. -/
theorem take_append_exact {α : Type} (a b : List α) :
    (a ++ b).take a.length = a := by
  induction a with
  | nil => simp
  | cons x xs ih => simp [ih]

/-- Helper: Dropping an exact prefix length from `a ++ b`. -/
theorem drop_append_exact {α : Type} (a b : List α) :
    (a ++ b).drop a.length = b := by
  induction a with
  | nil => simp
  | cons x xs ih => simp [ih]

/-- Theorem 11: Uncompressed RFC 1035 wire encoding is strictly injective on valid FQDNs. -/
theorem encodeFqdnUncompressed_injective (f1 f2 : Fqdn)
    (h1 : ValidFqdn f1) (h2 : ValidFqdn f2)
    (heq : encodeFqdnUncompressed f1 = encodeFqdnUncompressed f2) :
    f1 = f2 := by
  induction f1 generalizing f2 with
  | nil =>
    cases f2 with
    | nil => rfl
    | cons l2 r2 =>
      have hl2 := (validFqdn_cons_elim l2 r2 h2).1.1
      simp only [encodeFqdnUncompressed, encodeLabel, List.cons_append] at heq
      have h0 := List.cons.inj heq
      omega
  | cons l1 r1 ih =>
    cases f2 with
    | nil =>
      have hl1 := (validFqdn_cons_elim l1 r1 h1).1.1
      simp only [encodeFqdnUncompressed, encodeLabel, List.cons_append] at heq
      have h0 := List.cons.inj heq
      omega
    | cons l2 r2 =>
      have ⟨_, hr1⟩ := validFqdn_cons_elim l1 r1 h1
      have ⟨_, hr2⟩ := validFqdn_cons_elim l2 r2 h2
      simp only [encodeFqdnUncompressed, encodeLabel, List.cons_append] at heq
      have ⟨hlen, htail⟩ := List.cons.inj heq
      have hl_eq : l1 = l2 := by
        have ht1 := congrArg (List.take l1.length) htail
        rw [take_append_exact, hlen, take_append_exact] at ht1
        exact ht1
      have hr_eq : encodeFqdnUncompressed r1 = encodeFqdnUncompressed r2 := by
        have hd1 := congrArg (List.drop l1.length) htail
        rw [drop_append_exact, hlen, drop_append_exact] at hd1
        exact hd1
      rw [hl_eq, ih r2 hr1 hr2 hr_eq]

/-! ## Section 3: Fail-Closed Wire Name Decoder & Strict Backward-Pointer Acyclicity -/

/-- Fail-closed error codes matching `DnsPacketErr` in `zed/lib/net/dns_wire_packet.zed`. -/
inductive DnsErr where
  | truncated
  | pointerLoop
  | pointerOutOfBounds
  | invalidLabel
  | nameTooLong
  deriving DecidableEq, Repr

/-- Decoded wire name result with next wire offset, compression pointer hops, wire length, and steps. -/
structure DecodeOk where
  labels : Fqdn
  nextOffset : Nat
  ptrHops : Nat
  wireLen : Nat
  steps : Nat
  deriving DecidableEq, Repr

/-- Sum result of fail-closed wire name decoding. -/
inductive DecodeRes where
  | ok (r : DecodeOk)
  | err (e : DnsErr)
  deriving DecidableEq, Repr

/-- Extracts `n` bytes starting at `start` from `wire`. -/
def takeSlice (wire : List Nat) (start n : Nat) : List Nat :=
  (wire.drop start).take n

/-- Helper: `takeSlice` is invariant under appending bytes after `start + n`. -/
theorem takeSlice_append_left (wire extra : List Nat) (start n : Nat)
    (h : start + n ≤ wire.length) :
    takeSlice (wire ++ extra) start n = takeSlice wire start n := by
  simp only [takeSlice]
  rw [List.drop_append_of_le_length (by omega)]
  rw [List.take_append_of_le_length (by simp; omega)]

/-- Helper: `takeSlice` of `pfx ++ seg ++ sfx` at `pfx.length` of length `seg.length` is `seg`. -/
theorem takeSlice_middle (pfx seg sfx : List Nat) :
    takeSlice (pfx ++ seg ++ sfx) pfx.length seg.length = seg := by
  simp only [takeSlice, List.append_assoc]
  rw [drop_append_exact, take_append_exact]

/-- One valid RFC 1035 §4.1.4 + Z21 strictly-backward compression pointer edge `p → q` in `wire`. -/
def PtrStep (wire : List Nat) (p q : Nat) : Prop :=
  ∃ tag lo,
    wire[p]? = some tag ∧
    isPtrTag tag = true ∧
    wire[p + 1]? = some lo ∧
    q = decodePtrOffset tag lo ∧
    DNS_HDR_LEN ≤ q ∧
    q < p ∧
    q < wire.length

/-- Non-empty transitive closure (reachability in `≥ 1` hops) of strictly-backward pointer steps. -/
inductive PtrReachPlus (wire : List Nat) : Nat → Nat → Prop where
  | single {p q : Nat} : PtrStep wire p q → PtrReachPlus wire p q
  | step {p q r : Nat} : PtrStep wire p q → PtrReachPlus wire q r → PtrReachPlus wire p r

/-- Indexed `k`-hop backward pointer path in `wire`. -/
inductive PtrPathLen (wire : List Nat) : Nat → Nat → Nat → Prop where
  | zero (p : Nat) : PtrPathLen wire 0 p p
  | succ {k p q r : Nat} : PtrStep wire p q → PtrPathLen wire k q r → PtrPathLen wire (k + 1) p r

/-- Theorem 12: Every non-empty backward pointer chain strictly decreases wire offset. -/
theorem ptrReachPlus_strict_lt (wire : List Nat) {p q : Nat}
    (h : PtrReachPlus wire p q) : q < p := by
  induction h with
  | single hs =>
    rcases hs with ⟨_, _, _, _, _, _, _, hlt, _⟩
    exact hlt
  | step hs _ ih =>
    rcases hs with ⟨_, _, _, _, _, _, _, hlt, _⟩
    omega

/-- Theorem 13 (Strict Backward-Pointer Acyclicity): No offset can reach itself via backward pointers. -/
theorem ptrReachPlus_acyclic (wire : List Nat) (p : Nat) :
    ¬ PtrReachPlus wire p p := by
  intro h
  have hlt := ptrReachPlus_strict_lt wire h
  omega

/-- Theorem 14: Any `k`-hop pure backward pointer chain drops the offset by at least `k`. -/
theorem ptrPathLen_offset_drop (wire : List Nat) {k p r : Nat}
    (h : PtrPathLen wire k p r) : r + k ≤ p := by
  induction h with
  | zero _ => omega
  | succ hs _ ih =>
    rcases hs with ⟨_, _, _, _, _, _, _, hlt, _⟩
    omega

/-- Helper: Endpoint of any non-empty backward pointer path is at least `DNS_HDR_LEN`. -/
theorem ptrPathLen_end_ge_hdr (wire : List Nat) {k p r : Nat}
    (hk : 0 < k) (h : PtrPathLen wire k p r) : DNS_HDR_LEN ≤ r := by
  induction h with
  | zero _ => omega
  | @succ k' p' q' r' hs hrest ih =>
    cases hrest with
    | zero =>
      rcases hs with ⟨_, _, _, _, _, _, hhdr, _, _⟩
      exact hhdr
    | succ hs' hrest' =>
      exact ih (Nat.zero_lt_succ _)

/-- Theorem 15: Any non-empty pure backward pointer chain terminates in at most `p - DNS_HDR_LEN` hops. -/
theorem ptrPathLen_bounded_by_offset (wire : List Nat) {k p r : Nat}
    (hk : 0 < k) (h : PtrPathLen wire k p r) :
    k ≤ p - DNS_HDR_LEN := by
  have hdrop := ptrPathLen_offset_drop wire h
  have hhdr := ptrPathLen_end_ge_hdr wire hk h
  omega

/-- Explicit `Nat` well-founded ranking function proving total termination of interleaved
    regular labels + strictly-backward pointers WITHOUT any hop cap. -/
def decodeRank (wireLen wl pos : Nat) : Nat :=
  (DNS_MAX_NAME_LEN + 1 - wl) * (wireLen + 1) + pos

/-- Helper: Backward pointer step strictly decreases `decodeRank`. -/
theorem decodeRank_ptr_lt (wireLen wl pos tgt : Nat) (h : tgt < pos) :
    decodeRank wireLen wl tgt < decodeRank wireLen wl pos := by
  simp only [decodeRank]
  omega

/-- Helper: Regular label step (`tag ≥ 1`, `wl + 1 + tag ≤ 255`, `pos + 1 + tag < wireLen`)
    strictly decreases `decodeRank` even though `pos` increases. -/
theorem decodeRank_label_lt (wireLen wl pos tag : Nat)
    (htag : 1 ≤ tag) (hwl : wl + 1 + tag ≤ DNS_MAX_NAME_LEN)
    (hpos : pos + 1 + tag < wireLen) :
    decodeRank wireLen (wl + 1 + tag) (pos + 1 + tag) < decodeRank wireLen wl pos := by
  simp only [decodeRank, DNS_MAX_NAME_LEN] at *
  have h1 : (255 + 1 - (wl + 1 + tag)) + 1 ≤ 255 + 1 - wl := by omega
  have hmul : (255 + 1 - (wl + 1 + tag)) * (wireLen + 1) + (wireLen + 1)
      ≤ (255 + 1 - wl) * (wireLen + 1) := by
    calc (255 + 1 - (wl + 1 + tag)) * (wireLen + 1) + (wireLen + 1)
        = (255 + 1 - (wl + 1 + tag) + 1) * (wireLen + 1) := by rw [Nat.succ_mul]
      _ ≤ (255 + 1 - wl) * (wireLen + 1) := Nat.mul_le_mul_right (wireLen + 1) h1
  omega

/-- Hop-free total RFC 1035 wire decoder relying ONLY on strictly-backward pointers (`tgt < pos`)
    and the 255-byte name cap (`wl ≤ 255`), proving total termination on every packet without
    requiring any hop counter or fuel. -/
def decodeWalkWF (wire : List Nat) (pos wl hops : Nat) (jumped : Bool) (savedNext : Nat) :
    DecodeRes :=
  match wire[pos]? with
  | none => .err .truncated
  | some tag =>
    if tag == 0 then
      if wl + 1 > DNS_MAX_NAME_LEN then .err .nameTooLong
      else
        let nxt := if jumped then savedNext else pos + 1
        .ok { labels := [], nextOffset := nxt, ptrHops := hops, wireLen := wl + 1, steps := 1 }
    else if isPtrTag tag then
      match wire[pos + 1]? with
      | none => .err .truncated
      | some lo =>
        let tgt := decodePtrOffset tag lo
        if tgt == pos then .err .pointerLoop
        else if tgt < DNS_HDR_LEN ∨ tgt > pos ∨ tgt ≥ wire.length then
          .err .pointerOutOfBounds
        else
          let nxt := if jumped then savedNext else pos + 2
          match decodeWalkWF wire tgt wl (hops + 1) true nxt with
          | .err e => .err e
          | .ok r => .ok { r with steps := r.steps + 1 }
    else if isLabelTag tag then
      if pos + 1 + tag ≥ wire.length then
        .err .truncated
      else if wl + 1 + tag > DNS_MAX_NAME_LEN then
        .err .nameTooLong
      else
        let lbl := takeSlice wire (pos + 1) tag
        match decodeWalkWF wire (pos + 1 + tag) (wl + 1 + tag) hops jumped savedNext with
        | .err e => .err e
        | .ok r => .ok { r with labels := lbl :: r.labels, steps := r.steps + 1 }
    else
      .err .invalidLabel
termination_by decodeRank wire.length wl pos
decreasing_by
  · exact decodeRank_ptr_lt wire.length wl pos tgt (by
      rename_i hself hoob
      simp only [beq_iff_eq] at hself
      omega)
  · exact decodeRank_label_lt wire.length wl pos tag
      (by rename_i hlbl _ _; simp only [isLabelTag, decide_eq_true_eq] at hlbl; exact hlbl.1)
      (by omega)
      (by omega)

/-- Fuel-based executable RFC 1035 + Z21 decoder enforcing `DNS_MAX_PTR_HOPS = 128`,
    matching `dwp_decode_name_walk` in `zed/lib/net/dns_wire_packet_helpers.zed`. -/
def decodeWalkFuel (wire : List Nat) : Nat → Nat → Nat → Nat → Bool → Nat → DecodeRes
  | 0, _, _, _, _, _ => .err .pointerLoop
  | fuel + 1, pos, wl, hops, jumped, savedNext =>
    match wire[pos]? with
    | none => .err .truncated
    | some tag =>
      if tag == 0 then
        if wl + 1 > DNS_MAX_NAME_LEN then .err .nameTooLong
        else
          let nxt := if jumped then savedNext else pos + 1
          .ok { labels := [], nextOffset := nxt, ptrHops := hops, wireLen := wl + 1, steps := 1 }
      else if isPtrTag tag then
        match wire[pos + 1]? with
        | none => .err .truncated
        | some lo =>
          let tgt := decodePtrOffset tag lo
          if tgt == pos || hops ≥ DNS_MAX_PTR_HOPS then
            .err .pointerLoop
          else if tgt < DNS_HDR_LEN || tgt > pos || tgt ≥ wire.length then
            .err .pointerOutOfBounds
          else
            let nxt := if jumped then savedNext else pos + 2
            match decodeWalkFuel wire fuel tgt wl (hops + 1) true nxt with
            | .err e => .err e
            | .ok r => .ok { r with steps := r.steps + 1 }
      else if isLabelTag tag then
        if pos + 1 + tag ≥ wire.length then
          .err .truncated
        else if wl + 1 + tag > DNS_MAX_NAME_LEN then
          .err .nameTooLong
        else
          let lbl := takeSlice wire (pos + 1) tag
          match decodeWalkFuel wire fuel (pos + 1 + tag) (wl + 1 + tag) hops jumped savedNext with
          | .err e => .err e
          | .ok r => .ok { r with labels := lbl :: r.labels, steps := r.steps + 1 }
      else
        .err .invalidLabel

/-- Top-level executable RFC 1035 wire name decoder with provably sufficient `256`-step budget. -/
def decodeName (wire : List Nat) (off : Nat) : DecodeRes :=
  decodeWalkFuel wire DNS_WALK_FUEL off 0 0 false 0

/-- Exact remaining-step upper bound for `decodeWalkFuel` from `(wl, hops)`. -/
def remSteps (wl hops : Nat) : Nat :=
  (DNS_MAX_NAME_LEN - wl) / 2 + (DNS_MAX_PTR_HOPS - hops) + 1

/-- Theorem 16: From initial state `(wl = 0, hops = 0)`, `remSteps 0 0 = 256 = DNS_WALK_FUEL`. -/
theorem remSteps_initial : remSteps 0 0 = DNS_WALK_FUEL := rfl

/-- Theorem 17 (Fuel Independence / Strict Step Sufficiency): For any two fuels both at least
    `remSteps wl hops`, `decodeWalkFuel` returns the exact same result (never runs out of fuel). -/
theorem decodeWalkFuel_fuel_indep (wire : List Nat) (f1 f2 pos wl hops : Nat)
    (jumped : Bool) (savedNext : Nat)
    (hf1 : remSteps wl hops ≤ f1) (hf2 : remSteps wl hops ≤ f2) :
    decodeWalkFuel wire f1 pos wl hops jumped savedNext =
    decodeWalkFuel wire f2 pos wl hops jumped savedNext := by
  induction f1 generalizing f2 pos wl hops jumped savedNext with
  | zero =>
    simp only [remSteps] at hf1
    omega
  | succ f1' ih =>
    cases f2 with
    | zero =>
      simp only [remSteps] at hf2
      omega
    | succ f2' =>
      simp only [decodeWalkFuel]
      cases hget : wire[pos]? with
      | none => rfl
      | some tag =>
        dsimp only
        split
        · rfl
        · split
          · cases hlo : wire[pos + 1]? with
            | none => rfl
            | some lo =>
              dsimp only
              split
              · rfl
              · split
                · rfl
                · have hhops : hops < DNS_MAX_PTR_HOPS := by
                    rename_i hcond _
                    simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, not_or] at hcond
                    omega
                  have hrem1 : remSteps wl (hops + 1) ≤ f1' := by
                    simp only [remSteps, DNS_MAX_PTR_HOPS] at *; omega
                  have hrem2 : remSteps wl (hops + 1) ≤ f2' := by
                    simp only [remSteps, DNS_MAX_PTR_HOPS] at *; omega
                  rw [ih f2' (decodePtrOffset tag lo) wl (hops + 1) true
                    (if jumped then savedNext else pos + 2) hrem1 hrem2]
          · split
            · split
              · rfl
              · split
                · rfl
                · have htag : 1 ≤ tag := by
                    rename_i hlbl _ _
                    simp only [isLabelTag, decide_eq_true_eq] at hlbl
                    exact hlbl.1
                  have hwl : wl + 1 + tag ≤ DNS_MAX_NAME_LEN := by
                    rename_i hwlnot; omega
                  have hrem1 : remSteps (wl + 1 + tag) hops ≤ f1' := by
                    simp only [remSteps, DNS_MAX_NAME_LEN] at *; omega
                  have hrem2 : remSteps (wl + 1 + tag) hops ≤ f2' := by
                    simp only [remSteps, DNS_MAX_NAME_LEN] at *; omega
                  rw [ih f2' (pos + 1 + tag) (wl + 1 + tag) hops jumped savedNext hrem1 hrem2]
            · rfl

/-- Theorem 18 (Strict Result Bounds & Frozen `nextOffset` Invariant): Every successful
    `decodeWalkFuel` output from `hops ≤ DNS_MAX_PTR_HOPS` satisfies strict step, hop,
    wire-length, and frozen-`nextOffset` bounds. -/
theorem decodeWalkFuel_ok_bounds (wire : List Nat) (fuel pos wl hops : Nat)
    (jumped : Bool) (savedNext : Nat) (r : DecodeOk)
    (hhops_in : hops ≤ DNS_MAX_PTR_HOPS)
    (hok : decodeWalkFuel wire fuel pos wl hops jumped savedNext = .ok r) :
    r.steps ≤ remSteps wl hops ∧
    r.ptrHops ≤ DNS_MAX_PTR_HOPS ∧
    r.wireLen ≤ DNS_MAX_NAME_LEN ∧
    hops ≤ r.ptrHops ∧
    wl + fqdnWireLen r.labels = r.wireLen ∧
    (jumped = true → r.nextOffset = savedNext) := by
  induction fuel generalizing pos wl hops jumped savedNext r with
  | zero => simp [decodeWalkFuel] at hok
  | succ f' ih =>
    simp only [decodeWalkFuel] at hok
    cases hget : wire[pos]? with
    | none => simp [hget] at hok
    | some tag =>
      rw [hget] at hok
      dsimp only at hok
      split at hok
      · split at hok
        · cases hok
        · injection hok with hr
          subst hr
          dsimp only
          refine ⟨by simp [remSteps], hhops_in, by omega, Nat.le_refl _, by simp [fqdnWireLen], ?_⟩
          intro hj; simp [hj]
      · split at hok
        · cases hlo : wire[pos + 1]? with
          | none => simp [hlo] at hok
          | some lo =>
            rw [hlo] at hok
            dsimp only at hok
            split at hok
            · cases hok
            · split at hok
              · cases hok
              · have hhops_lt : hops < DNS_MAX_PTR_HOPS := by
                  rename_i hcond _
                  simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, not_or] at hcond
                  omega
                cases hrec : decodeWalkFuel wire f' (decodePtrOffset tag lo) wl (hops + 1) true
                    (if jumped then savedNext else pos + 2) with
                | err e => simp [hrec] at hok
                | ok r' =>
                  rw [hrec] at hok
                  injection hok with hr
                  subst hr
                  dsimp only
                  have ⟨hs, hh, hwl, hhl, hfl, hnxt⟩ := ih _ _ _ _ _ _ (by omega) hrec
                  refine ⟨?_, hh, hwl, by omega, hfl, ?_⟩
                  · simp only [remSteps, DNS_MAX_PTR_HOPS] at hs hhops_lt ⊢; omega
                  · intro hj; simpa [hj] using hnxt rfl
        · split at hok
          · split at hok
            · cases hok
            · split at hok
              · cases hok
              · have htag : 1 ≤ tag := by
                  rename_i hlbl _ _
                  simp only [isLabelTag, decide_eq_true_eq] at hlbl
                  exact hlbl.1
                have hpos_lt : pos + 1 + tag < wire.length := by
                  rename_i hlen _; omega
                have hwl_le : wl + 1 + tag ≤ DNS_MAX_NAME_LEN := by
                  rename_i hwlnot; omega
                cases hrec : decodeWalkFuel wire f' (pos + 1 + tag) (wl + 1 + tag)
                    hops jumped savedNext with
                | err e => simp [hrec] at hok
                | ok r' =>
                  rw [hrec] at hok
                  injection hok with hr
                  subst hr
                  dsimp only
                  have ⟨hs, hh, hwl, hhl, hfl, hnxt⟩ := ih _ _ _ _ _ _ hhops_in hrec
                  have hlbl_len : (takeSlice wire (pos + 1) tag).length = tag := by
                    simp only [takeSlice, List.length_take, List.length_drop]
                    omega
                  refine ⟨?_, hh, hwl, hhl, ?_, hnxt⟩
                  · simp only [remSteps, DNS_MAX_NAME_LEN] at hs hwl_le ⊢; omega
                  · simp only [fqdnWireLen, hlbl_len]
                    omega
          · cases hok

/-- Theorem 19 (Top-Level Strict Termination & Resource Bounds): Any successful `decodeName`
    terminates in at most `256` steps, traverses at most `128` pointer hops, and produces an
    FQDN whose wire length is exact (`fqdnWireLen r.labels = r.wireLen ≤ 255`). -/
theorem decodeName_ok_bounds (wire : List Nat) (off : Nat) (r : DecodeOk)
    (hok : decodeName wire off = .ok r) :
    r.steps ≤ DNS_WALK_FUEL ∧
    r.ptrHops ≤ DNS_MAX_PTR_HOPS ∧
    r.wireLen ≤ DNS_MAX_NAME_LEN ∧
    fqdnWireLen r.labels = r.wireLen := by
  have ⟨hs, hh, hwl, _, hfl, _⟩ :=
    decodeWalkFuel_ok_bounds wire DNS_WALK_FUEL off 0 0 false 0 r (Nat.zero_le _) hok
  exact ⟨by simpa [remSteps_initial] using hs, hh, hwl, by omega⟩

/-- Theorem 20 (Append-Only Frame Lemma): Appending arbitrary bytes `extra` to `wire` preserves
    every successful `decodeWalkFuel` result bit-for-bit. -/
theorem decodeWalkFuel_append_frame (wire extra : List Nat) (fuel pos wl hops : Nat)
    (jumped : Bool) (savedNext : Nat) (r : DecodeOk)
    (hok : decodeWalkFuel wire fuel pos wl hops jumped savedNext = .ok r) :
    decodeWalkFuel (wire ++ extra) fuel pos wl hops jumped savedNext = .ok r := by
  induction fuel generalizing pos wl hops jumped savedNext r with
  | zero => simp [decodeWalkFuel] at hok
  | succ f' ih =>
    simp only [decodeWalkFuel] at hok ⊢
    cases hget : wire[pos]? with
    | none => simp [hget] at hok
    | some tag =>
      have hpos_lt : pos < wire.length := by
        cases Nat.lt_or_ge pos wire.length with
        | inl h => exact h
        | inr h => rw [List.getElem?_eq_none h] at hget; cases hget
      have hget' : (wire ++ extra)[pos]? = some tag := by
        rw [List.getElem?_append_left hpos_lt, hget]
      rw [hget] at hok
      rw [hget']
      dsimp only at hok ⊢
      split at hok
      · rename_i hzero
        simp only [hzero, ↓reduceIte]
        exact hok
      · rename_i hzero
        simp only [hzero]
        split at hok
        · rename_i hptr
          simp only [hptr, ↓reduceIte]
          cases hlo : wire[pos + 1]? with
          | none => simp [hlo] at hok
          | some lo =>
            have hp1_lt : pos + 1 < wire.length := by
              cases Nat.lt_or_ge (pos + 1) wire.length with
              | inl h => exact h
              | inr h => rw [List.getElem?_eq_none h] at hlo; cases hlo
            have hlo' : (wire ++ extra)[pos + 1]? = some lo := by
              rw [List.getElem?_append_left hp1_lt, hlo]
            rw [hlo] at hok
            rw [hlo']
            dsimp only at hok ⊢
            split at hok
            · cases hok
            · rename_i hloop
              simp only [hloop]
              split at hok
              · cases hok
              · rename_i hoob
                have hoob' : ¬ (decide (decodePtrOffset tag lo < DNS_HDR_LEN) ||
                    decide (decodePtrOffset tag lo > pos) ||
                    decide (decodePtrOffset tag lo ≥ (wire ++ extra).length)) = true := by
                  simp only [Bool.or_eq_true, decide_eq_true_eq, List.length_append, not_or] at hoob ⊢
                  omega
                simp only [hoob']
                cases hrec : decodeWalkFuel wire f' (decodePtrOffset tag lo) wl (hops + 1) true
                    (if jumped then savedNext else pos + 2) with
                | err e => simp [hrec] at hok
                | ok r' =>
                  rw [hrec] at hok
                  rw [ih _ _ _ _ _ _ hrec]
                  exact hok
        · rename_i hptr
          simp only [hptr]
          split at hok
          · rename_i hlbl
            simp only [hlbl, ↓reduceIte]
            split at hok
            · cases hok
            · rename_i hlen
              have hlen' : ¬ (pos + 1 + tag ≥ (wire ++ extra).length) := by
                simp only [List.length_append]; omega
              simp only [hlen', ↓reduceIte]
              split at hok
              · cases hok
              · rename_i hwl
                simp only [hwl, ↓reduceIte]
                have hslice : takeSlice (wire ++ extra) (pos + 1) tag =
                    takeSlice wire (pos + 1) tag :=
                  takeSlice_append_left wire extra (pos + 1) tag (by omega)
                rw [hslice]
                cases hrec : decodeWalkFuel wire f' (pos + 1 + tag) (wl + 1 + tag)
                    hops jumped savedNext with
                | err e => simp [hrec] at hok
                | ok r' =>
                  rw [hrec] at hok
                  rw [ih _ _ _ _ _ _ hrec]
                  exact hok
          · cases hok

/-- Theorem 21: Top-level `decodeName` is invariant under appending bytes to the wire packet. -/
theorem decodeName_append_frame (wire extra : List Nat) (off : Nat) (r : DecodeOk)
    (hok : decodeName wire off = .ok r) :
    decodeName (wire ++ extra) off = .ok r :=
  decodeWalkFuel_append_frame wire extra DNS_WALK_FUEL off 0 0 false 0 r hok

/-- Helper (General Parameter-Shifting Lemma): Shifting `(wl0, hops0)` by `(+dwl, +dhops)`
    preserves decoding whenever the shifted wire length and hop count stay within bounds. -/
theorem decodeWalkFuel_shift_gen (wire : List Nat) (fuel pos wl0 hops0 dwl dhops : Nat)
    (jumped0 jumped1 : Bool) (saved0 saved1 : Nat) (r : DecodeOk)
    (hhops0 : hops0 ≤ DNS_MAX_PTR_HOPS)
    (hok : decodeWalkFuel wire fuel pos wl0 hops0 jumped0 saved0 = .ok r)
    (hwl_ok : r.wireLen + dwl ≤ DNS_MAX_NAME_LEN)
    (hhops_ok : r.ptrHops + dhops ≤ DNS_MAX_PTR_HOPS)
    (hj_imp : jumped0 = true → jumped1 = true) :
    decodeWalkFuel wire fuel pos (wl0 + dwl) (hops0 + dhops) jumped1 saved1 =
    .ok { labels := r.labels,
          nextOffset := if jumped1 then saved1 else r.nextOffset,
          ptrHops := r.ptrHops + dhops,
          wireLen := r.wireLen + dwl,
          steps := r.steps } := by
  induction fuel generalizing pos wl0 hops0 jumped0 jumped1 saved0 saved1 r with
  | zero => simp [decodeWalkFuel] at hok
  | succ f' ih =>
    simp only [decodeWalkFuel] at hok ⊢
    cases hget : wire[pos]? with
    | none => simp [hget] at hok
    | some tag =>
      rw [hget] at hok
      dsimp only at hok ⊢
      split at hok
      · rename_i hzero
        simp only [hzero, ↓reduceIte]
        split at hok
        · cases hok
        · injection hok with hr
          subst hr
          dsimp only at hwl_ok hhops_ok ⊢
          have hwl1 : ¬ (wl0 + dwl + 1 > DNS_MAX_NAME_LEN) := by omega
          simp only [hwl1, ↓reduceIte]
          cases hj1 : jumped1
          · have hj0 : jumped0 = false := by
              cases hj0' : jumped0
              · rfl
              · exact absurd (hj_imp hj0') (by rw [hj1]; decide)
            simp [hj0]
            omega
          · simp
            omega
      · rename_i hzero
        simp only [hzero, Bool.false_eq_true, ↓reduceIte]
        split at hok
        · rename_i hptr
          simp only [hptr, ↓reduceIte]
          cases hlo : wire[pos + 1]? with
          | none => simp [hlo] at hok
          | some lo =>
            rw [hlo] at hok
            dsimp only at hok ⊢
            split at hok
            · cases hok
            · rename_i hloop0
              split at hok
              · cases hok
              · rename_i hoob0
                have hself_ne : decodePtrOffset tag lo ≠ pos := by
                  simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, not_or] at hloop0
                  exact hloop0.1
                have hhops0_lt : hops0 < DNS_MAX_PTR_HOPS := by
                  simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, not_or] at hloop0
                  omega
                cases hrec : decodeWalkFuel wire f' (decodePtrOffset tag lo) wl0 (hops0 + 1) true
                    (if jumped0 then saved0 else pos + 2) with
                | err e => simp [hrec] at hok
                | ok r' =>
                  rw [hrec] at hok
                  injection hok with hr
                  subst hr
                  dsimp only at hwl_ok hhops_ok ⊢
                  have ⟨_, _, _, hge, _, hnxt0⟩ :=
                    decodeWalkFuel_ok_bounds wire f' (decodePtrOffset tag lo) wl0 (hops0 + 1) true
                      (if jumped0 then saved0 else pos + 2) r' (by omega) hrec
                  have hloop1 : ¬ ((decodePtrOffset tag lo == pos) ||
                      decide (hops0 + dhops ≥ DNS_MAX_PTR_HOPS)) = true := by
                    simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, not_or]
                    exact ⟨hself_ne, by omega⟩
                  simp only [hloop1, hoob0]
                  have hih := ih (decodePtrOffset tag lo) wl0 (hops0 + 1) true true
                    (if jumped0 then saved0 else pos + 2)
                    (if jumped1 then saved1 else pos + 2)
                    r' (by omega) hrec hwl_ok hhops_ok (fun _ => rfl)
                  have hadd : hops0 + 1 + dhops = hops0 + dhops + 1 := by omega
                  rw [hadd] at hih
                  rw [hih]
                  simp only [↓reduceIte]
                  cases hj1 : jumped1
                  · have hj0 : jumped0 = false := by
                      cases hj0' : jumped0
                      · rfl
                      · exact absurd (hj_imp hj0') (by rw [hj1]; decide)
                    have hn : r'.nextOffset = pos + 2 := by simpa [hj0] using hnxt0 rfl
                    simp [hn]
                  · simp
        · rename_i hptr
          simp only [hptr, Bool.false_eq_true, ↓reduceIte]
          split at hok
          · rename_i hlbl
            simp only [hlbl, ↓reduceIte]
            split at hok
            · cases hok
            · rename_i hlen
              simp only [hlen, ↓reduceIte]
              split at hok
              · cases hok
              · rename_i hwl0
                cases hrec : decodeWalkFuel wire f' (pos + 1 + tag) (wl0 + 1 + tag)
                    hops0 jumped0 saved0 with
                | err e => simp [hrec] at hok
                | ok r' =>
                  rw [hrec] at hok
                  injection hok with hr
                  subst hr
                  dsimp only at hwl_ok hhops_ok ⊢
                  have ⟨_, _, _, _, hfl, _⟩ :=
                    decodeWalkFuel_ok_bounds wire f' (pos + 1 + tag) (wl0 + 1 + tag)
                      hops0 jumped0 saved0 r' hhops0 hrec
                  have hwl1 : ¬ (wl0 + dwl + 1 + tag > DNS_MAX_NAME_LEN) := by
                    have hpos := fqdnWireLen_pos r'.labels
                    omega
                  simp only [hwl1, ↓reduceIte]
                  have hih := ih (pos + 1 + tag) (wl0 + 1 + tag) hops0 jumped0 jumped1
                    saved0 saved1 r' hhops0 hrec hwl_ok hhops_ok hj_imp
                  have hadd : wl0 + 1 + tag + dwl = wl0 + dwl + 1 + tag := by omega
                  rw [hadd] at hih
                  rw [hih]
          · cases hok

/-- Theorem 22 (Zero-Base Parameter-Shifting Lemma): Any zero-based `decodeWalkFuel` result
    shifts cleanly to arbitrary `(wl, hops, jumped, savedNext)` within RFC 1035 / Z21 limits. -/
theorem decodeWalkFuel_shift (wire : List Nat) (fuel pos wl hops : Nat)
    (jumped : Bool) (savedNext : Nat) (r : DecodeOk)
    (hok : decodeWalkFuel wire fuel pos 0 0 false 0 = .ok r)
    (hwl_ok : r.wireLen + wl ≤ DNS_MAX_NAME_LEN)
    (hhops_ok : r.ptrHops + hops ≤ DNS_MAX_PTR_HOPS) :
    decodeWalkFuel wire fuel pos wl hops jumped savedNext =
    .ok { labels := r.labels,
          nextOffset := if jumped then savedNext else r.nextOffset,
          ptrHops := r.ptrHops + hops,
          wireLen := r.wireLen + wl,
          steps := r.steps } := by
  have h := decodeWalkFuel_shift_gen wire fuel pos 0 0 wl hops false jumped 0 savedNext r
    (Nat.zero_le _) hok hwl_ok hhops_ok (fun h => by cases h)
  simpa using h

/-! ## Section 4: Uncompressed & Suffix-Compressed Lossless Round-Trip Soundness -/

/-- Helper: Uncompressed wire encoding round-trips through `decodeWalkFuel` with `0` pointer hops. -/
theorem decodeWalkFuel_uncompressed_roundtrip (fqdn : Fqdn) (pfx sfx : List Nat)
    (fuel wl hops : Nat) (jumped : Bool) (savedNext : Nat)
    (hvalid : ValidFqdn fqdn)
    (hwl : wl + fqdnWireLen fqdn ≤ DNS_MAX_NAME_LEN)
    (hfuel : fqdn.length + 1 ≤ fuel) :
    decodeWalkFuel (pfx ++ encodeFqdnUncompressed fqdn ++ sfx)
      fuel pfx.length wl hops jumped savedNext =
    .ok { labels := fqdn,
          nextOffset := if jumped then savedNext else pfx.length + fqdnWireLen fqdn,
          ptrHops := hops,
          wireLen := wl + fqdnWireLen fqdn,
          steps := fqdn.length + 1 } := by
  induction fqdn generalizing pfx fuel wl with
  | nil =>
    cases fuel with
    | zero => simp at hfuel
    | succ f' =>
      simp only [encodeFqdnUncompressed, decodeWalkFuel, fqdnWireLen]
      have hget : (pfx ++ [0] ++ sfx)[pfx.length]? = some 0 := by
        rw [List.append_assoc, List.getElem?_append_right (Nat.le_refl _)]
        simp
      rw [hget]
      have hwl1 : ¬ (wl + 1 > DNS_MAX_NAME_LEN) := by
        simp only [fqdnWireLen] at hwl; omega
      simp [hwl1]
  | cons l rest ih =>
    cases fuel with
    | zero => simp at hfuel
    | succ f' =>
      have ⟨hl, hrest⟩ := validFqdn_cons_elim l rest hvalid
      have hl_ge1 : 1 ≤ l.length := hl.1
      have hl_le63 : l.length ≤ DNS_MAX_LABEL_LEN := hl.2.1
      have hget : (pfx ++ encodeFqdnUncompressed (l :: rest) ++ sfx)[pfx.length]? =
          some l.length := by
        simp only [encodeFqdnUncompressed, encodeLabel]
        rw [List.append_assoc, List.append_assoc, List.getElem?_append_right (Nat.le_refl _)]
        simp
      have hne0 : ¬ (l.length == 0) = true := by
        simp only [beq_iff_eq]; omega
      have hnotptr : isPtrTag l.length = false := by
        unfold isPtrTag DNS_PTR_MASK
        simp only [decide_eq_false_iff_not]
        unfold DNS_MAX_LABEL_LEN at hl_le63
        omega
      have hislbl : isLabelTag l.length = true := by
        unfold isLabelTag
        simp only [decide_eq_true_eq]
        exact ⟨hl_ge1, hl_le63⟩
      have hlen_lt : ¬ (pfx.length + 1 + l.length ≥
          (pfx ++ encodeFqdnUncompressed (l :: rest) ++ sfx).length) := by
        simp only [List.length_append, encodeFqdnUncompressed_length, fqdnWireLen]
        have hrpos := fqdnWireLen_pos rest
        omega
      have hwl_ok : ¬ (wl + 1 + l.length > DNS_MAX_NAME_LEN) := by
        simp only [fqdnWireLen] at hwl
        have hrpos := fqdnWireLen_pos rest
        omega
      have hwire_eq : pfx ++ encodeFqdnUncompressed (l :: rest) ++ sfx =
          (pfx ++ encodeLabel l) ++ encodeFqdnUncompressed rest ++ sfx := by
        simp [encodeFqdnUncompressed, List.append_assoc]
      have hslice : takeSlice (pfx ++ encodeFqdnUncompressed (l :: rest) ++ sfx)
          (pfx.length + 1) l.length = l := by
        have hre : pfx ++ encodeFqdnUncompressed (l :: rest) ++ sfx =
            (pfx ++ [l.length]) ++ l ++ (encodeFqdnUncompressed rest ++ sfx) := by
          simp [encodeFqdnUncompressed, encodeLabel, List.append_assoc]
        rw [hre]
        simpa [List.length_append] using
          takeSlice_middle (pfx ++ [l.length]) l (encodeFqdnUncompressed rest ++ sfx)
      simp only [decodeWalkFuel, hget, hne0, hnotptr, hislbl, hlen_lt, hwl_ok, hslice, ↓reduceIte,
        Bool.false_eq_true]
      rw [hwire_eq]
      have hnext_pos : pfx.length + 1 + l.length = (pfx ++ encodeLabel l).length := by
        simp [encodeLabel, List.length_append]; omega
      rw [hnext_pos]
      have hih := ih (pfx ++ encodeLabel l) f' (wl + 1 + l.length) hrest
        (by simp only [fqdnWireLen] at hwl; omega)
        (by simp only [List.length_cons] at hfuel; omega)
      rw [hih]
      cases jumped <;> simp only [DecodeRes.ok.injEq, DecodeOk.mk.injEq, fqdnWireLen,
        encodeLabel, List.length_append, List.length_cons, ↓reduceIte, Bool.false_eq_true,
        true_and, and_true] <;> omega

/-- Theorem 23 (Uncompressed FQDN Lossless Round-Trip): Any valid RFC 1035 FQDN encoded after
    any prefix `pfx` decodes losslessly with `ptrHops = 0`, exact `nextOffset`, and exact `wireLen`. -/
theorem decodeName_uncompressed_roundtrip (fqdn : Fqdn) (pfx sfx : List Nat)
    (hvalid : ValidFqdn fqdn) :
    decodeName (pfx ++ encodeFqdnUncompressed fqdn ++ sfx) pfx.length =
    .ok { labels := fqdn,
          nextOffset := pfx.length + fqdnWireLen fqdn,
          ptrHops := 0,
          wireLen := fqdnWireLen fqdn,
          steps := fqdn.length + 1 } := by
  have hlen := validFqdn_length_le_127 fqdn hvalid
  have h := decodeWalkFuel_uncompressed_roundtrip fqdn pfx sfx DNS_WALK_FUEL 0 0 false 0
    hvalid (by simpa using hvalid.2) (by simp only [DNS_WALK_FUEL]; omega)
  simpa [decodeName] using h

/-! ### Exact-Case Suffix-Compression Encoder & Inductive Soundness -/

/-- Suffix-compression dictionary entry mapping a previously emitted non-empty FQDN suffix to its
    wire offset. -/
structure CompEntry where
  suffix : Fqdn
  offset : Nat
  deriving DecidableEq, Repr

/-- Wire packet encoder state with append-only byte buffer and suffix-compression table. -/
structure EncState where
  buf : List Nat
  dict : List CompEntry
  deriving DecidableEq, Repr

/-- Looks up an exact FQDN suffix in the compression dictionary. -/
def dictLookup (dict : List CompEntry) (target : Fqdn) : Option Nat :=
  match dict with
  | [] => none
  | e :: rest => if e.suffix == target then some e.offset else dictLookup rest target

/-- Helper: Any offset returned by `dictLookup` belongs to an entry in `dict`. -/
theorem dictLookup_mem (dict : List CompEntry) (target : Fqdn) (off : Nat)
    (h : dictLookup dict target = some off) :
    ∃ e ∈ dict, e.suffix = target ∧ e.offset = off := by
  induction dict with
  | nil => simp [dictLookup] at h
  | cons e rest ih =>
    simp only [dictLookup] at h
    split at h
    · rename_i heq
      injection h with hoff
      exact ⟨e, List.mem_cons_self .., by simpa [beq_iff_eq] using heq, hoff⟩
    · rcases ih h with ⟨e', hmem, hsuf, hoff⟩
      exact ⟨e', List.mem_cons_of_mem _ hmem, hsuf, hoff⟩

/-- Executable RFC 1035 suffix-compression encoder matching `dwp_encode_name_state`:
    reuses a prior suffix via a 2-byte backward compression pointer `0xC000 | hit` when present,
    otherwise emits a literal label, recurses on the tail, and records `(fqdn, startOff)` if
    `startOff ≤ DNS_PTR_MAX_OFF`. -/
def encodeNameCompressed (st : EncState) : Fqdn → EncState
  | [] => { st with buf := st.buf ++ [0] }
  | l :: rest =>
    match dictLookup st.dict (l :: rest) with
    | some hit =>
      { st with buf := st.buf ++ encodePtrBytes hit }
    | none =>
      let startOff := st.buf.length
      let st1 : EncState := { st with buf := st.buf ++ encodeLabel l }
      let st2 := encodeNameCompressed st1 rest
      let dict' := if startOff ≤ DNS_PTR_MAX_OFF
                   then { suffix := l :: rest, offset := startOff } :: st2.dict
                   else st2.dict
      { buf := st2.buf, dict := dict' }

/-- Inductive compression dictionary soundness invariant:
    1. Packet already contains the 12-byte RFC 1035 header (`DNS_HDR_LEN ≤ st.buf.length`).
    2. Every dictionary entry `(suf, off)` points to a valid, non-empty, 14-bit-addressable
       wire suffix at `DNS_HDR_LEN ≤ off < st.buf.length` that decodes losslessly to `suf`
       with `ptrHops + 1 ≤ suf.length` (strictly `< 128` hops since `suf.length ≤ 127`). -/
def DictSound (st : EncState) : Prop :=
  DNS_HDR_LEN ≤ st.buf.length ∧
  ∀ e ∈ st.dict,
    DNS_HDR_LEN ≤ e.offset ∧
    e.offset < st.buf.length ∧
    e.offset ≤ DNS_PTR_MAX_OFF ∧
    ValidFqdn e.suffix ∧
    e.suffix ≠ [] ∧
    ∃ r : DecodeOk,
      decodeName st.buf e.offset = .ok r ∧
      r.labels = e.suffix ∧
      r.wireLen = fqdnWireLen e.suffix ∧
      r.ptrHops + 1 ≤ e.suffix.length

/-- Theorem 24: A freshly initialized packet with a 12-byte header and empty dictionary satisfies `DictSound`. -/
theorem dictSound_empty (hdr : List Nat) (hhdr : DNS_HDR_LEN ≤ hdr.length) :
    DictSound { buf := hdr, dict := [] } :=
  ⟨hhdr, fun _ h => by cases h⟩

/-- Theorem 25: Appending bytes to a `DictSound` state preserves `DictSound` via the Frame Lemma. -/
theorem dictSound_append (st : EncState) (extra : List Nat) (h : DictSound st) :
    DictSound { buf := st.buf ++ extra, dict := st.dict } := by
  refine ⟨by simp only [List.length_append]; have := h.1; omega, ?_⟩
  intro e he
  rcases h.2 e he with ⟨hhdr, hlt, hmax, hval, hne, r, hdec, hlbl, hwl, hhops⟩
  exact ⟨hhdr, by simp only [List.length_append]; omega, hmax, hval, hne, r,
    decodeName_append_frame st.buf extra e.offset r hdec, hlbl, hwl, hhops⟩

/-- Helper: One-step unfolding of `decodeName` for a valid 2-byte backward pointer at `pos`. -/
theorem decodeName_step_ptr (wire : List Nat) (pos hit : Nat) (r : DecodeOk)
    (hhdr : DNS_HDR_LEN ≤ hit) (hlt : hit < pos) (hmax : hit ≤ DNS_PTR_MAX_OFF)
    (hget_hi : wire[pos]? = some (DNS_PTR_MASK + hit / 256))
    (hget_lo : wire[pos + 1]? = some (hit % 256))
    (hpos_lt : pos < wire.length)
    (hrec : decodeWalkFuel wire 255 hit 0 1 true (pos + 2) = .ok r) :
    decodeName wire pos = .ok { r with steps := r.steps + 1 } := by
  have hptr_valid := encodePtrBytes_valid hit hmax
  have hptr_rt := decodePtrOffset_encodePtrBytes hit hmax
  have hne0 : ¬ (DNS_PTR_MASK + hit / 256 == 0) = true := by
    unfold DNS_PTR_MASK; simp only [beq_iff_eq]; omega
  have hloop : ¬ ((hit == pos) || decide (0 ≥ DNS_MAX_PTR_HOPS)) = true := by
    unfold DNS_MAX_PTR_HOPS; simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, not_or]; omega
  have hoob : ¬ (decide (hit < DNS_HDR_LEN) || decide (hit > pos) ||
      decide (hit ≥ wire.length)) = true := by
    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or]; omega
  unfold decodeName DNS_WALK_FUEL
  unfold decodeWalkFuel
  rw [hget_hi]
  dsimp only
  simp only [hne0, hptr_valid.1, hget_lo, hptr_rt, hloop, hoob, ↓reduceIte, Bool.false_eq_true]
  rw [hrec]

/-- Helper: One-step unfolding of `decodeName` for a valid literal label `l` at `pos`. -/
theorem decodeName_step_label (wire : List Nat) (pos : Nat) (l : Label) (r : DecodeOk)
    (hl : ValidLabel l)
    (hget : wire[pos]? = some l.length)
    (hlen_lt : pos + 1 + l.length < wire.length)
    (hslice : takeSlice wire (pos + 1) l.length = l)
    (hrec : decodeWalkFuel wire 255 (pos + 1 + l.length) (1 + l.length) 0 false 0 = .ok r) :
    decodeName wire pos = .ok { r with labels := l :: r.labels, steps := r.steps + 1 } := by
  have hl_ge1 : 1 ≤ l.length := hl.1
  have hl_le63 : l.length ≤ DNS_MAX_LABEL_LEN := hl.2.1
  have hne0 : ¬ (l.length == 0) = true := by simp only [beq_iff_eq]; omega
  have hnotptr : isPtrTag l.length = false := by
    unfold isPtrTag DNS_PTR_MASK; simp only [decide_eq_false_iff_not]
    unfold DNS_MAX_LABEL_LEN at hl_le63; omega
  have hislbl : isLabelTag l.length = true := by
    unfold isLabelTag; simp only [decide_eq_true_eq]; exact ⟨hl_ge1, hl_le63⟩
  have hnotlen : ¬ (pos + 1 + l.length ≥ wire.length) := by omega
  have hnotwl : ¬ (0 + 1 + l.length > DNS_MAX_NAME_LEN) := by
    unfold DNS_MAX_NAME_LEN DNS_MAX_LABEL_LEN at *; omega
  unfold decodeName DNS_WALK_FUEL
  unfold decodeWalkFuel
  rw [hget]
  dsimp only
  simp only [hne0, hnotptr, hislbl, hnotlen, hnotwl, ↓reduceIte, Bool.false_eq_true]
  rw [hslice, show 0 + 1 + l.length = 1 + l.length from by omega, hrec]

/-- Theorem 26 (Compressed FQDN Lossless Round-Trip & Strict Hop Bound):
    Encoding any valid FQDN onto a `DictSound` state:
    1. Only appends bytes (`∃ delta, st'.buf = st.buf ++ delta`),
    2. Preserves `DictSound st'`,
    3. Decodes losslessly at `st.buf.length` to the EXACT input `fqdn`, with
       `nextOffset = st'.buf.length`, `wireLen = fqdnWireLen fqdn`, and
       `ptrHops ≤ fqdn.length ≤ 127 < DNS_MAX_PTR_HOPS`. -/
theorem encodeNameCompressed_sound (st : EncState) (fqdn : Fqdn)
    (hdict : DictSound st) (hvalid : ValidFqdn fqdn) :
    let st' := encodeNameCompressed st fqdn
    (∃ delta, st'.buf = st.buf ++ delta) ∧
    DictSound st' ∧
    ∃ r : DecodeOk,
      decodeName st'.buf st.buf.length = .ok r ∧
      r.labels = fqdn ∧
      r.nextOffset = st'.buf.length ∧
      r.wireLen = fqdnWireLen fqdn ∧
      r.ptrHops ≤ fqdn.length := by
  induction fqdn generalizing st with
  | nil =>
    dsimp only [encodeNameCompressed]
    refine ⟨⟨[0], rfl⟩, dictSound_append st [0] hdict, ?_⟩
    have hdec := decodeName_uncompressed_roundtrip [] st.buf [] hvalid
    simp only [encodeFqdnUncompressed, List.append_nil, fqdnWireLen, List.length_nil] at hdec
    exact ⟨_, hdec, rfl, by simp [List.length_append], rfl, Nat.zero_le _⟩
  | cons l rest ih =>
    dsimp only [encodeNameCompressed]
    cases hlook : dictLookup st.dict (l :: rest) with
    | some hit =>
      dsimp only
      rcases dictLookup_mem st.dict (l :: rest) hit hlook with ⟨e, he_mem, he_suf, he_off⟩
      rcases hdict.2 e he_mem with ⟨hhdr, hlt, hmax, _, _, r0, hdec0, hlbl0, hwl0, hhops0⟩
      rw [he_suf] at hlbl0 hwl0 hhops0
      rw [he_off] at hhdr hlt hmax hdec0
      have hframe : decodeName (st.buf ++ encodePtrBytes hit) hit = .ok r0 :=
        decodeName_append_frame st.buf (encodePtrBytes hit) hit r0 hdec0
      have hlen127 : (l :: rest).length ≤ 127 := validFqdn_length_le_127 (l :: rest) hvalid
      have hget_hi : (st.buf ++ encodePtrBytes hit)[st.buf.length]? =
          some (DNS_PTR_MASK + hit / 256) := by
        rw [List.getElem?_append_right (Nat.le_refl _)]; simp [encodePtrBytes]
      have hget_lo : (st.buf ++ encodePtrBytes hit)[st.buf.length + 1]? =
          some (hit % 256) := by
        rw [List.getElem?_append_right (by omega)]
        have : st.buf.length + 1 - st.buf.length = 1 := by omega
        simp [this, encodePtrBytes]
      have hshifted256 := decodeWalkFuel_shift (st.buf ++ encodePtrBytes hit) DNS_WALK_FUEL
        hit 0 1 true (st.buf.length + 2) r0 hframe
        (by rw [hwl0]; have := hvalid.2; omega)
        (by unfold DNS_MAX_PTR_HOPS; omega)
      have hshifted255 : decodeWalkFuel (st.buf ++ encodePtrBytes hit) 255
          hit 0 1 true (st.buf.length + 2) =
          .ok { labels := r0.labels, nextOffset := st.buf.length + 2,
                ptrHops := r0.ptrHops + 1, wireLen := r0.wireLen + 0, steps := r0.steps } := by
        rw [decodeWalkFuel_fuel_indep (st.buf ++ encodePtrBytes hit) 255 DNS_WALK_FUEL
          hit 0 1 true (st.buf.length + 2)
          (by simp [remSteps, DNS_MAX_NAME_LEN, DNS_MAX_PTR_HOPS])
          (by simp [remSteps, DNS_MAX_NAME_LEN, DNS_MAX_PTR_HOPS, DNS_WALK_FUEL])]
        simpa using hshifted256
      have hdec_ptr := decodeName_step_ptr (st.buf ++ encodePtrBytes hit) st.buf.length hit _
        hhdr hlt hmax hget_hi hget_lo
        (by simp [List.length_append, encodePtrBytes_length]) hshifted255
      refine ⟨⟨encodePtrBytes hit, rfl⟩, dictSound_append st (encodePtrBytes hit) hdict,
        _, hdec_ptr, hlbl0, by simp [List.length_append, encodePtrBytes_length],
        by dsimp only; omega, by dsimp only; omega⟩
    | none =>
      dsimp only
      have ⟨hl, hrest⟩ := validFqdn_cons_elim l rest hvalid
      let st1 : EncState := { buf := st.buf ++ encodeLabel l, dict := st.dict }
      have hdict1 : DictSound st1 := dictSound_append st (encodeLabel l) hdict
      have ⟨⟨delta2, hbuf2⟩, hdict2, r_rest, hdec_rest, hlbl_rest, hnxt_rest, hwl_rest, hhops_rest⟩ :=
        ih st1 hdict1 hrest
      let st2 := encodeNameCompressed st1 rest
      have hbuf2_eq : st2.buf = st.buf ++ encodeLabel l ++ delta2 := by
        simpa [st1, st2, List.append_assoc] using hbuf2
      have hlen_delta2 : 1 ≤ delta2.length := by
        cases h0 : st2.buf[st1.buf.length]? with
        | none =>
          have hnone : decodeName st2.buf st1.buf.length = .err .truncated := by
            unfold decodeName DNS_WALK_FUEL decodeWalkFuel; rw [h0]
          rw [hnone] at hdec_rest; cases hdec_rest
        | some _ =>
          have hlt : st1.buf.length < st2.buf.length := by
            cases Nat.lt_or_ge st1.buf.length st2.buf.length with
            | inl h => exact h
            | inr h => rw [List.getElem?_eq_none h] at h0; cases h0
          rw [hbuf2] at hlt
          simp only [List.length_append] at hlt
          omega
      have hget_l : st2.buf[st.buf.length]? = some l.length := by
        rw [hbuf2_eq, List.append_assoc, List.getElem?_append_right (Nat.le_refl _)]
        simp [encodeLabel]
      have hlen_lt : st.buf.length + 1 + l.length < st2.buf.length := by
        rw [hbuf2_eq]; simp only [List.length_append, encodeLabel, List.length_cons]; omega
      have hslice : takeSlice st2.buf (st.buf.length + 1) l.length = l := by
        have hre : st2.buf = (st.buf ++ [l.length]) ++ l ++ delta2 := by
          rw [hbuf2_eq]; simp [encodeLabel, List.append_assoc]
        rw [hre]
        simpa [List.length_append] using takeSlice_middle (st.buf ++ [l.length]) l delta2
      have hst1_len : st.buf.length + 1 + l.length = st1.buf.length := by
        simp [st1, encodeLabel, List.length_append]; omega
      have hrest_len127 : rest.length ≤ 127 := validFqdn_length_le_127 rest hrest
      have hshifted256 := decodeWalkFuel_shift st2.buf DNS_WALK_FUEL
        st1.buf.length (1 + l.length) 0 false 0 r_rest hdec_rest
        (by rw [hwl_rest]; have := hvalid.2; simp only [fqdnWireLen] at this; omega)
        (by unfold DNS_MAX_PTR_HOPS; omega)
      have hshifted255 : decodeWalkFuel st2.buf 255 (st.buf.length + 1 + l.length) (1 + l.length) 0 false 0 =
          .ok { labels := r_rest.labels, nextOffset := r_rest.nextOffset,
                ptrHops := r_rest.ptrHops, wireLen := r_rest.wireLen + (1 + l.length),
                steps := r_rest.steps } := by
        rw [hst1_len]
        rw [decodeWalkFuel_fuel_indep st2.buf 255 DNS_WALK_FUEL
          st1.buf.length (1 + l.length) 0 false 0
          (by have := hl.1; simp only [remSteps, DNS_MAX_NAME_LEN, DNS_MAX_PTR_HOPS]; omega)
          (by simp only [remSteps, DNS_MAX_NAME_LEN, DNS_MAX_PTR_HOPS, DNS_WALK_FUEL]; omega)]
        simpa using hshifted256
      have hdec_full := decodeName_step_label st2.buf st.buf.length l _
        hl hget_l hlen_lt hslice hshifted255
      have hdict_new : DictSound {
          buf := st2.buf,
          dict := (if st.buf.length ≤ DNS_PTR_MAX_OFF
                   then { suffix := l :: rest, offset := st.buf.length } :: st2.dict
                   else st2.dict) } := by
        split
        · rename_i hmax_off
          refine ⟨hdict2.1, ?_⟩
          intro e he
          simp only [List.mem_cons] at he
          rcases he with rfl | he_old
          · refine ⟨hdict.1, ?_, hmax_off, hvalid, List.cons_ne_nil l rest, _, hdec_full,
              by dsimp only; rw [hlbl_rest],
              by dsimp only; simp only [fqdnWireLen]; omega,
              by dsimp only; simp only [List.length_cons]; omega⟩
            rw [hbuf2_eq]; simp only [List.length_append, encodeLabel, List.length_cons]; omega
          · exact hdict2.2 e he_old
        · exact hdict2
      refine ⟨⟨encodeLabel l ++ delta2, by simpa [List.append_assoc] using hbuf2_eq⟩,
        hdict_new, _, hdec_full,
        by dsimp only; rw [hlbl_rest],
        by dsimp only; exact hnxt_rest,
        by dsimp only; simp only [fqdnWireLen]; omega,
        by dsimp only; simp only [List.length_cons]; omega⟩

/-- Encodes a list of FQDNs sequentially using suffix compression, returning the final state
    and the list of `(fqdn, wireOffset)` pairs where each name was written. -/
def encodeManyCompressed (st : EncState) : List Fqdn → EncState × List (Fqdn × Nat)
  | [] => (st, [])
  | f :: rest =>
    let off := st.buf.length
    let st1 := encodeNameCompressed st f
    let (st2, recs) := encodeManyCompressed st1 rest
    (st2, (f, off) :: recs)

/-- Theorem 27 (Multi-Name Compressed Packet Lossless Round-Trip):
    Encoding any list of valid FQDNs into a packet preserves `DictSound` and guarantees that
    EVERY encoded name at its recorded offset decodes losslessly in the FINAL packet with
    `ptrHops ≤ f.length ≤ 127 < 128`. -/
theorem encodeManyCompressed_sound (st : EncState) (names : List Fqdn)
    (hdict : DictSound st) (hvalid : ∀ f ∈ names, ValidFqdn f) :
    let res := encodeManyCompressed st names
    (∃ delta, res.1.buf = st.buf ++ delta) ∧
    DictSound res.1 ∧
    ∀ p ∈ res.2, ∃ r : DecodeOk,
      decodeName res.1.buf p.2 = .ok r ∧
      r.labels = p.1 ∧
      r.wireLen = fqdnWireLen p.1 ∧
      r.ptrHops ≤ p.1.length := by
  induction names generalizing st with
  | nil =>
    exact ⟨⟨[], by simp [encodeManyCompressed]⟩, hdict, fun _ h => by cases h⟩
  | cons f rest ih =>
    have hf : ValidFqdn f := hvalid f (List.mem_cons_self ..)
    have hrest : ∀ x ∈ rest, ValidFqdn x := fun x hx => hvalid x (List.mem_cons_of_mem _ hx)
    have ⟨⟨d1, hb1⟩, hd1, r1, hdec1, hlbl1, _, hwl1, hhops1⟩ :=
      encodeNameCompressed_sound st f hdict hf
    have ⟨⟨d2, hb2⟩, hd2, hall2⟩ := ih (encodeNameCompressed st f) hd1 hrest
    dsimp only [encodeManyCompressed]
    refine ⟨⟨d1 ++ d2, by rw [hb2, hb1, List.append_assoc]⟩, hd2, ?_⟩
    intro p hp
    simp only [List.mem_cons] at hp
    rcases hp with rfl | hp2
    · refine ⟨r1, ?_, hlbl1, hwl1, hhops1⟩
      rw [hb2]
      exact decodeName_append_frame (encodeNameCompressed st f).buf d2 st.buf.length r1 hdec1
    · exact hall2 p hp2

/-! ### Case-Insensitive RFC 1035 §2.3.3 / §4.1.4 Suffix Compression -/

/-- ASCII uppercase-to-lowercase folding (`'A'..'Z'` → `'a'..'z'`), matching `suffix_key` in Z21. -/
def asciiLower (b : Nat) : Nat :=
  if 65 ≤ b ∧ b ≤ 90 then b + 32 else b

/-- Case-insensitive DNS label equality (RFC 1035 §2.3.3). -/
def labelEqCI (l1 l2 : Label) : Bool :=
  l1.map asciiLower == l2.map asciiLower

/-- Case-insensitive DNS FQDN equality (RFC 1035 §2.3.3). -/
def fqdnEqCI (f1 f2 : Fqdn) : Bool :=
  f1.map (List.map asciiLower) == f2.map (List.map asciiLower)

/-- Theorem 28: `asciiLower` is strictly idempotent (`asciiLower (asciiLower b) = asciiLower b`). -/
theorem asciiLower_idem (b : Nat) : asciiLower (asciiLower b) = asciiLower b := by
  unfold asciiLower
  by_cases h : (65 ≤ b ∧ b ≤ 90)
  · simp [h]; omega
  · simp [h]

/-- Theorem 29: `fqdnEqCI` is an equivalence relation (reflexive, symmetric, transitive). -/
theorem fqdnEqCI_equiv :
    (∀ f, fqdnEqCI f f = true) ∧
    (∀ f1 f2, fqdnEqCI f1 f2 = true → fqdnEqCI f2 f1 = true) ∧
    (∀ f1 f2 f3, fqdnEqCI f1 f2 = true → fqdnEqCI f2 f3 = true → fqdnEqCI f1 f3 = true) := by
  refine ⟨fun f => by simp [fqdnEqCI], fun f1 f2 h => ?_, fun f1 f2 f3 h12 h23 => ?_⟩
  · simp only [fqdnEqCI, beq_iff_eq] at h ⊢; exact h.symm
  · simp only [fqdnEqCI, beq_iff_eq] at h12 h23 ⊢; exact h12.trans h23

/-- Theorem 30: Case-insensitively equal FQDNs have identical label counts and wire lengths. -/
theorem fqdnEqCI_preserves_lengths (f1 f2 : Fqdn) (h : fqdnEqCI f1 f2 = true) :
    f1.length = f2.length ∧ fqdnWireLen f1 = fqdnWireLen f2 := by
  simp only [fqdnEqCI, beq_iff_eq] at h
  induction f1 generalizing f2 with
  | nil =>
    cases f2 with
    | nil => exact ⟨rfl, rfl⟩
    | cons _ _ => simp at h
  | cons l1 r1 ih =>
    cases f2 with
    | nil => simp at h
    | cons l2 r2 =>
      simp only [List.map_cons] at h
      have ⟨hl, hr⟩ := List.cons.inj h
      have hllen : l1.length = l2.length := by
        have := congrArg List.length hl
        simpa [List.length_map] using this
      have ⟨hrlen, hrwl⟩ := ih r2 hr
      exact ⟨by simp [hrlen], by simp [fqdnWireLen, hllen, hrwl]⟩

/-- Case-insensitive dictionary lookup matching Z21 `dwp_encode_name_state`. -/
def dictLookupCI (dict : List CompEntry) (target : Fqdn) : Option Nat :=
  match dict with
  | [] => none
  | e :: rest => if fqdnEqCI e.suffix target then some e.offset else dictLookupCI rest target

/-- Helper: Any offset returned by `dictLookupCI` matches an entry case-insensitively. -/
theorem dictLookupCI_mem (dict : List CompEntry) (target : Fqdn) (off : Nat)
    (h : dictLookupCI dict target = some off) :
    ∃ e ∈ dict, fqdnEqCI e.suffix target = true ∧ e.offset = off := by
  induction dict with
  | nil => simp [dictLookupCI] at h
  | cons e rest ih =>
    simp only [dictLookupCI] at h
    split at h
    · rename_i heq
      injection h with hoff
      exact ⟨e, List.mem_cons_self .., heq, hoff⟩
    · rcases ih h with ⟨e', hmem, hsuf, hoff⟩
      exact ⟨e', List.mem_cons_of_mem _ hmem, hsuf, hoff⟩

/-- Executable RFC 1035 case-insensitive suffix-compression encoder matching Z21. -/
def encodeNameCompressedCI (st : EncState) : Fqdn → EncState
  | [] => { st with buf := st.buf ++ [0] }
  | l :: rest =>
    match dictLookupCI st.dict (l :: rest) with
    | some hit =>
      { st with buf := st.buf ++ encodePtrBytes hit }
    | none =>
      let startOff := st.buf.length
      let st1 : EncState := { st with buf := st.buf ++ encodeLabel l }
      let st2 := encodeNameCompressedCI st1 rest
      let dict' := if startOff ≤ DNS_PTR_MAX_OFF
                   then { suffix := l :: rest, offset := startOff } :: st2.dict
                   else st2.dict
      { buf := st2.buf, dict := dict' }

/-- Case-insensitive dictionary soundness invariant for `encodeNameCompressedCI`. -/
def DictSoundCI (st : EncState) : Prop :=
  DNS_HDR_LEN ≤ st.buf.length ∧
  ∀ e ∈ st.dict,
    DNS_HDR_LEN ≤ e.offset ∧
    e.offset < st.buf.length ∧
    e.offset ≤ DNS_PTR_MAX_OFF ∧
    ValidFqdn e.suffix ∧
    e.suffix ≠ [] ∧
    ∃ r : DecodeOk,
      decodeName st.buf e.offset = .ok r ∧
      fqdnEqCI r.labels e.suffix = true ∧
      r.wireLen = fqdnWireLen e.suffix ∧
      r.ptrHops + 1 ≤ e.suffix.length

/-- Helper: Appending bytes preserves `DictSoundCI`. -/
theorem dictSoundCI_append (st : EncState) (extra : List Nat) (h : DictSoundCI st) :
    DictSoundCI { buf := st.buf ++ extra, dict := st.dict } := by
  refine ⟨by simp only [List.length_append]; have := h.1; omega, ?_⟩
  intro e he
  rcases h.2 e he with ⟨hhdr, hlt, hmax, hval, hne, r, hdec, hci, hwl, hhops⟩
  exact ⟨hhdr, by simp only [List.length_append]; omega, hmax, hval, hne, r,
    decodeName_append_frame st.buf extra e.offset r hdec, hci, hwl, hhops⟩

/-- Theorem 31 (Case-Insensitive Suffix-Compression Soundness):
    `encodeNameCompressedCI` preserves `DictSoundCI` and round-trips every valid FQDN losslessly
    up to RFC 1035 §2.3.3 case-insensitive equivalence with `ptrHops ≤ fqdn.length ≤ 127 < 128`. -/
theorem encodeNameCompressedCI_sound (st : EncState) (fqdn : Fqdn)
    (hdict : DictSoundCI st) (hvalid : ValidFqdn fqdn) :
    let st' := encodeNameCompressedCI st fqdn
    (∃ delta, st'.buf = st.buf ++ delta) ∧
    DictSoundCI st' ∧
    ∃ r : DecodeOk,
      decodeName st'.buf st.buf.length = .ok r ∧
      fqdnEqCI r.labels fqdn = true ∧
      r.nextOffset = st'.buf.length ∧
      r.wireLen = fqdnWireLen fqdn ∧
      r.ptrHops ≤ fqdn.length := by
  induction fqdn generalizing st with
  | nil =>
    dsimp only [encodeNameCompressedCI]
    refine ⟨⟨[0], rfl⟩, dictSoundCI_append st [0] hdict, ?_⟩
    have hdec := decodeName_uncompressed_roundtrip [] st.buf [] hvalid
    simp only [encodeFqdnUncompressed, List.append_nil, fqdnWireLen, List.length_nil] at hdec
    exact ⟨_, hdec, by simp [fqdnEqCI], by simp [List.length_append], rfl, Nat.zero_le _⟩
  | cons l rest ih =>
    dsimp only [encodeNameCompressedCI]
    cases hlook : dictLookupCI st.dict (l :: rest) with
    | some hit =>
      dsimp only
      rcases dictLookupCI_mem st.dict (l :: rest) hit hlook with ⟨e, he_mem, he_ci, he_off⟩
      rcases hdict.2 e he_mem with ⟨hhdr, hlt, hmax, _, _, r0, hdec0, hci0, hwl0, hhops0⟩
      rw [he_off] at hhdr hlt hmax hdec0
      have ⟨hlen_eq, hwl_eq⟩ := fqdnEqCI_preserves_lengths e.suffix (l :: rest) he_ci
      have hci_full : fqdnEqCI r0.labels (l :: rest) = true :=
        fqdnEqCI_equiv.2.2 r0.labels e.suffix (l :: rest) hci0 he_ci
      have hframe := decodeName_append_frame st.buf (encodePtrBytes hit) hit r0 hdec0
      have hlen127 := validFqdn_length_le_127 (l :: rest) hvalid
      have hget_hi : (st.buf ++ encodePtrBytes hit)[st.buf.length]? =
          some (DNS_PTR_MASK + hit / 256) := by
        rw [List.getElem?_append_right (Nat.le_refl _)]; simp [encodePtrBytes]
      have hget_lo : (st.buf ++ encodePtrBytes hit)[st.buf.length + 1]? =
          some (hit % 256) := by
        rw [List.getElem?_append_right (by omega)]
        have : st.buf.length + 1 - st.buf.length = 1 := by omega
        simp [this, encodePtrBytes]
      have hshifted256 := decodeWalkFuel_shift (st.buf ++ encodePtrBytes hit) DNS_WALK_FUEL
        hit 0 1 true (st.buf.length + 2) r0 hframe
        (by rw [hwl0, hwl_eq]; have := hvalid.2; omega)
        (by unfold DNS_MAX_PTR_HOPS; omega)
      have hshifted255 : decodeWalkFuel (st.buf ++ encodePtrBytes hit) 255
          hit 0 1 true (st.buf.length + 2) =
          .ok { labels := r0.labels, nextOffset := st.buf.length + 2,
                ptrHops := r0.ptrHops + 1, wireLen := r0.wireLen + 0, steps := r0.steps } := by
        rw [decodeWalkFuel_fuel_indep (st.buf ++ encodePtrBytes hit) 255 DNS_WALK_FUEL
          hit 0 1 true (st.buf.length + 2)
          (by simp [remSteps, DNS_MAX_NAME_LEN, DNS_MAX_PTR_HOPS])
          (by simp [remSteps, DNS_MAX_NAME_LEN, DNS_MAX_PTR_HOPS, DNS_WALK_FUEL])]
        simpa using hshifted256
      have hdec_ptr := decodeName_step_ptr (st.buf ++ encodePtrBytes hit) st.buf.length hit _
        hhdr hlt hmax hget_hi hget_lo
        (by simp [List.length_append, encodePtrBytes_length]) hshifted255
      refine ⟨⟨encodePtrBytes hit, rfl⟩, dictSoundCI_append st (encodePtrBytes hit) hdict,
        _, hdec_ptr, hci_full, by simp [List.length_append, encodePtrBytes_length],
        by dsimp only; omega, by dsimp only; omega⟩
    | none =>
      dsimp only
      have ⟨hl, hrest⟩ := validFqdn_cons_elim l rest hvalid
      let st1 : EncState := { buf := st.buf ++ encodeLabel l, dict := st.dict }
      have hdict1 : DictSoundCI st1 := dictSoundCI_append st (encodeLabel l) hdict
      have ⟨⟨delta2, hbuf2⟩, hdict2, r_rest, hdec_rest, hci_rest, hnxt_rest, hwl_rest, hhops_rest⟩ :=
        ih st1 hdict1 hrest
      let st2 := encodeNameCompressedCI st1 rest
      have hbuf2_eq : st2.buf = st.buf ++ encodeLabel l ++ delta2 := by
        simpa [st1, st2, List.append_assoc] using hbuf2
      have hlen_delta2 : 1 ≤ delta2.length := by
        cases h0 : st2.buf[st1.buf.length]? with
        | none =>
          have hnone : decodeName st2.buf st1.buf.length = .err .truncated := by
            unfold decodeName DNS_WALK_FUEL decodeWalkFuel; rw [h0]
          rw [hnone] at hdec_rest; cases hdec_rest
        | some _ =>
          have hlt : st1.buf.length < st2.buf.length := by
            cases Nat.lt_or_ge st1.buf.length st2.buf.length with
            | inl h => exact h
            | inr h => rw [List.getElem?_eq_none h] at h0; cases h0
          rw [hbuf2] at hlt
          simp only [List.length_append] at hlt
          omega
      have hget_l : st2.buf[st.buf.length]? = some l.length := by
        rw [hbuf2_eq, List.append_assoc, List.getElem?_append_right (Nat.le_refl _)]
        simp [encodeLabel]
      have hlen_lt : st.buf.length + 1 + l.length < st2.buf.length := by
        rw [hbuf2_eq]; simp only [List.length_append, encodeLabel, List.length_cons]; omega
      have hslice : takeSlice st2.buf (st.buf.length + 1) l.length = l := by
        have hre : st2.buf = (st.buf ++ [l.length]) ++ l ++ delta2 := by
          rw [hbuf2_eq]; simp [encodeLabel, List.append_assoc]
        rw [hre]
        simpa [List.length_append] using takeSlice_middle (st.buf ++ [l.length]) l delta2
      have hst1_len : st.buf.length + 1 + l.length = st1.buf.length := by
        simp [st1, encodeLabel, List.length_append]; omega
      have hrest_len127 := validFqdn_length_le_127 rest hrest
      have hshifted256 := decodeWalkFuel_shift st2.buf DNS_WALK_FUEL
        st1.buf.length (1 + l.length) 0 false 0 r_rest hdec_rest
        (by rw [hwl_rest]; have := hvalid.2; simp only [fqdnWireLen] at this; omega)
        (by unfold DNS_MAX_PTR_HOPS; omega)
      have hshifted255 : decodeWalkFuel st2.buf 255 (st.buf.length + 1 + l.length) (1 + l.length) 0 false 0 =
          .ok { labels := r_rest.labels, nextOffset := r_rest.nextOffset,
                ptrHops := r_rest.ptrHops, wireLen := r_rest.wireLen + (1 + l.length),
                steps := r_rest.steps } := by
        rw [hst1_len]
        rw [decodeWalkFuel_fuel_indep st2.buf 255 DNS_WALK_FUEL
          st1.buf.length (1 + l.length) 0 false 0
          (by have := hl.1; simp only [remSteps, DNS_MAX_NAME_LEN, DNS_MAX_PTR_HOPS]; omega)
          (by simp only [remSteps, DNS_MAX_NAME_LEN, DNS_MAX_PTR_HOPS, DNS_WALK_FUEL]; omega)]
        simpa using hshifted256
      have hdec_full := decodeName_step_label st2.buf st.buf.length l _
        hl hget_l hlen_lt hslice hshifted255
      have hci_cons : fqdnEqCI (l :: r_rest.labels) (l :: rest) = true := by
        simp only [fqdnEqCI, beq_iff_eq, List.map_cons] at hci_rest ⊢
        rw [hci_rest]
      have hdict_new : DictSoundCI {
          buf := st2.buf,
          dict := (if st.buf.length ≤ DNS_PTR_MAX_OFF
                   then { suffix := l :: rest, offset := st.buf.length } :: st2.dict
                   else st2.dict) } := by
        split
        · rename_i hmax_off
          refine ⟨hdict2.1, ?_⟩
          intro e he
          simp only [List.mem_cons] at he
          rcases he with rfl | he_old
          · refine ⟨hdict.1, ?_, hmax_off, hvalid, List.cons_ne_nil l rest, _, hdec_full,
              hci_cons,
              by dsimp only; simp only [fqdnWireLen]; omega,
              by dsimp only; simp only [List.length_cons]; omega⟩
            rw [hbuf2_eq]; simp only [List.length_append, encodeLabel, List.length_cons]; omega
          · exact hdict2.2 e he_old
        · exact hdict2
      refine ⟨⟨encodeLabel l ++ delta2, by simpa [List.append_assoc] using hbuf2_eq⟩,
        hdict_new, _, hdec_full, hci_cons,
        by dsimp only; exact hnxt_rest,
        by dsimp only; simp only [fqdnWireLen]; omega,
        by dsimp only; simp only [List.length_cons]; omega⟩

/-! ## Section 5: Negative-Control Refutation Theorems (`¬ ...`) -/

/-- Standard 12-byte zeroed DNS header for concrete packet witnesses. -/
def dummyHdr : List Nat := List.replicate 12 0

/-- Buggy Variant 1: Omits the `tgt == pos` and hop-cap checks (allows `tgt ≤ pos`), causing
    non-termination on a self-referencing pointer (`0xC0 0x0C` at offset 12). -/
def buggyDecodeAllowSelfPtr (wire : List Nat) : Nat → Nat → DecodeRes
  | 0, _ => .err .pointerLoop
  | fuel + 1, pos =>
    match wire[pos]? with
    | none => .err .truncated
    | some tag =>
      if tag == 0 then
        .ok { labels := [], nextOffset := pos + 1, ptrHops := 0, wireLen := 1, steps := 1 }
      else if isPtrTag tag then
        match wire[pos + 1]? with
        | none => .err .truncated
        | some lo =>
          let tgt := decodePtrOffset tag lo
          if tgt < DNS_HDR_LEN || tgt > pos || tgt ≥ wire.length then
            .err .pointerOutOfBounds
          else
            buggyDecodeAllowSelfPtr wire fuel tgt
      else .err .invalidLabel

/-- Self-pointer packet: 12-byte header followed by `0xC0 0x0C` (pointer to offset 12). -/
def selfPtrPacket : List Nat := dummyHdr ++ encodePtrBytes 12

/-- Negative Control 1: Buggy decoder allowing `tgt ≤ pos` NEVER succeeds for any finite fuel
    on `selfPtrPacket` (diverges / exhausts every fuel budget). -/
theorem neg_control_1_buggy_self_pointer_never_terminates (fuel : Nat) :
    ¬ ∃ r : DecodeOk, buggyDecodeAllowSelfPtr selfPtrPacket fuel 12 = .ok r := by
  induction fuel with
  | zero =>
    rintro ⟨r, h⟩
    simp [buggyDecodeAllowSelfPtr] at h
  | succ f' ih =>
    rintro ⟨r, h⟩
    have hstep : buggyDecodeAllowSelfPtr selfPtrPacket (f' + 1) 12 =
        buggyDecodeAllowSelfPtr selfPtrPacket f' 12 := rfl
    rw [hstep] at h
    exact ih ⟨r, h⟩

/-- Buggy Variant 2: Omits the `tgt > pos` backward-only guard (allows forward pointers),
    enabling a 2-node mutual cycle `12 → 14 → 12`. -/
def buggyDecodeAllowForwardPtr (wire : List Nat) : Nat → Nat → DecodeRes
  | 0, _ => .err .pointerLoop
  | fuel + 1, pos =>
    match wire[pos]? with
    | none => .err .truncated
    | some tag =>
      if tag == 0 then
        .ok { labels := [], nextOffset := pos + 1, ptrHops := 0, wireLen := 1, steps := 1 }
      else if isPtrTag tag then
        match wire[pos + 1]? with
        | none => .err .truncated
        | some lo =>
          let tgt := decodePtrOffset tag lo
          if tgt == pos then .err .pointerLoop
          else if tgt < DNS_HDR_LEN || tgt ≥ wire.length then .err .pointerOutOfBounds
          else buggyDecodeAllowForwardPtr wire fuel tgt
      else .err .invalidLabel

/-- Mutual 2-cycle packet: offset 12 points to 14 (`0xC0 0x0E`), offset 14 points to 12 (`0xC0 0x0C`). -/
def mutualCyclePacket : List Nat := dummyHdr ++ encodePtrBytes 14 ++ encodePtrBytes 12

/-- Negative Control 2: Buggy decoder allowing forward pointers NEVER terminates on the
    2-node mutual pointer cycle `12 ↔ 14` for any finite fuel. -/
theorem neg_control_2_buggy_forward_pointer_cycle_never_terminates (fuel : Nat) :
    ¬ ∃ r : DecodeOk,
        buggyDecodeAllowForwardPtr mutualCyclePacket fuel 12 = .ok r ∨
        buggyDecodeAllowForwardPtr mutualCyclePacket fuel 14 = .ok r := by
  induction fuel with
  | zero =>
    rintro ⟨r, h | h⟩ <;> simp [buggyDecodeAllowForwardPtr] at h
  | succ f' ih =>
    rintro ⟨r, h | h⟩
    · have hstep : buggyDecodeAllowForwardPtr mutualCyclePacket (f' + 1) 12 =
          buggyDecodeAllowForwardPtr mutualCyclePacket f' 14 := rfl
      rw [hstep] at h
      exact ih ⟨r, Or.inr h⟩
    · have hstep : buggyDecodeAllowForwardPtr mutualCyclePacket (f' + 1) 14 =
          buggyDecodeAllowForwardPtr mutualCyclePacket f' 12 := rfl
      rw [hstep] at h
      exact ih ⟨r, Or.inl h⟩

/-- Buggy Variant 3: Omits the `tgt < DNS_HDR_LEN` check, allowing pointers into the 12-byte
    DNS header (offset `0..11`). -/
def buggyDecodeAllowHdrPtr (wire : List Nat) (pos : Nat) : DecodeRes :=
  match wire[pos]? with
  | none => .err .truncated
  | some tag =>
    if isPtrTag tag then
      match wire[pos + 1]? with
      | none => .err .truncated
      | some lo =>
        let tgt := decodePtrOffset tag lo
        if tgt == pos then .err .pointerLoop
        else if tgt > pos || tgt ≥ wire.length then .err .pointerOutOfBounds
        else decodeName wire tgt
    else decodeName wire pos

/-- Header-pointer packet: 12 zero header bytes followed by `0xC0 0x00` (pointer into header offset 0). -/
def hdrPtrPacket : List Nat := dummyHdr ++ encodePtrBytes 0

/-- Negative Control 3: Buggy decoder without header-offset guard fails to reject `hdrPtrPacket`
    (silently decodes header byte `0x00` as root domain instead of `.err .pointerOutOfBounds`). -/
theorem neg_control_3_buggy_header_pointer_not_rejected :
    ¬ (buggyDecodeAllowHdrPtr hdrPtrPacket 12 = .err .pointerOutOfBounds) := by
  decide

/-- Buggy Variant 4: Omits the RFC 1035 §2.3.4 `wl + 1 + tag ≤ 255` wire-length cap, accepting
    a 256-octet wire name when started at accumulated wire length `wl = 250` with a 5-byte label. -/
def buggyDecodeNoLenCap (wire : List Nat) : Nat → Nat → Nat → DecodeRes
  | 0, _, _ => .err .pointerLoop
  | fuel + 1, pos, wl =>
    match wire[pos]? with
    | none => .err .truncated
    | some tag =>
      if tag == 0 then
        .ok { labels := [], nextOffset := pos + 1, ptrHops := 0, wireLen := wl + 1, steps := 1 }
      else if isLabelTag tag then
        if pos + 1 + tag ≥ wire.length then .err .truncated
        else
          let lbl := takeSlice wire (pos + 1) tag
          match buggyDecodeNoLenCap wire fuel (pos + 1 + tag) (wl + 1 + tag) with
          | .err e => .err e
          | .ok r => .ok { r with labels := lbl :: r.labels, steps := r.steps + 1 }
      else .err .invalidLabel

/-- Short 6-byte label packet (`"hello"`, 5 bytes + length + root = 7 wire bytes) used to test
    boundary crossing from `wl = 250` to `256 > 255`. -/
def boundaryLabelPacket : List Nat := dummyHdr ++ [5, 104, 101, 108, 108, 111, 0]

/-- Negative Control 4: Buggy decoder without the 255-byte wire-length cap accepts a label that
    pushes wire length to `256 > 255`, whereas our sound decoder rejects it with `.err .nameTooLong`. -/
theorem neg_control_4_buggy_no_name_len_cap_accepts_over_255 :
    ¬ (buggyDecodeNoLenCap boundaryLabelPacket 10 12 250 = .err .nameTooLong) ∧
    decodeWalkFuel boundaryLabelPacket 10 12 250 0 false 0 = .err .nameTooLong := by
  decide

/-- Buggy Variant 5: Omits the reserved-tag (`0x40..0xBF`) rejection and treats any non-zero,
    non-pointer tag byte `< 192` as a label length. -/
def buggyDecodeNoReservedCheck (wire : List Nat) (pos : Nat) : DecodeRes :=
  match wire[pos]? with
  | none => .err .truncated
  | some tag =>
    if tag == 0 then
      .ok { labels := [], nextOffset := pos + 1, ptrHops := 0, wireLen := 1, steps := 1 }
    else if isPtrTag tag then .err .pointerOutOfBounds
    else if pos + 1 + tag ≥ wire.length then .err .truncated
    else .ok { labels := [takeSlice wire (pos + 1) tag], nextOffset := pos + 1 + tag,
               ptrHops := 0, wireLen := 1 + tag, steps := 1 }

/-- Packet with reserved EDNS0/extended tag byte `0x41` (`65`) followed by 66 bytes. -/
def reservedTagPacket : List Nat := dummyHdr ++ (65 :: List.replicate 66 97)

/-- Negative Control 5: Buggy decoder without reserved-tag guard fails to reject `0x41` with
    `.err .invalidLabel`, whereas our sound decoder fails closed with `.err .invalidLabel`. -/
theorem neg_control_5_buggy_no_reserved_tag_check_accepts_0x41 :
    ¬ (buggyDecodeNoReservedCheck reservedTagPacket 12 = .err .invalidLabel) ∧
    decodeName reservedTagPacket 12 = .err .invalidLabel := by
  decide

/-- Buggy Variant 6: Overwrites `nextOffset` on root termination even AFTER following a
    compression pointer (`jumped = true`), corrupting the packet stream cursor. -/
def buggyDecodeMutableNextOffset (wire : List Nat) : Nat → Nat → DecodeRes
  | 0, _ => .err .pointerLoop
  | fuel + 1, pos =>
    match wire[pos]? with
    | none => .err .truncated
    | some tag =>
      if tag == 0 then
        -- BUG: ignores `jumped` and overwrites `nextOffset` with `pos + 1`!
        .ok { labels := [], nextOffset := pos + 1, ptrHops := 0, wireLen := 1, steps := 1 }
      else if isPtrTag tag then
        match wire[pos + 1]? with
        | none => .err .truncated
        | some lo =>
          let tgt := decodePtrOffset tag lo
          if tgt == pos then .err .pointerLoop
          else if tgt < DNS_HDR_LEN || tgt > pos || tgt ≥ wire.length then .err .pointerOutOfBounds
          else buggyDecodeMutableNextOffset wire fuel tgt
      else if isLabelTag tag then
        if pos + 1 + tag ≥ wire.length then .err .truncated
        else
          let lbl := takeSlice wire (pos + 1) tag
          match buggyDecodeMutableNextOffset wire fuel (pos + 1 + tag) with
          | .err e => .err e
          | .ok r => .ok { r with labels := lbl :: r.labels }
      else .err .invalidLabel

/-- Compressed packet: `"com"` at offset 12 (`[3, 99, 111, 109, 0]`, ends at 17), followed by
    `"a.com"` at offset 17 (`[1, 97, 0xC0, 0x0C]`, ends at 21). -/
def compressedTwoNamePacket : List Nat :=
  dummyHdr ++ [3, 99, 111, 109, 0] ++ [1, 97] ++ encodePtrBytes 12

/-- Negative Control 6: Buggy decoder that mutates `nextOffset` after a pointer jump returns
    offset `17` instead of `21` (corrupting subsequent RR parsing), whereas our sound decoder
    freezes `nextOffset = 21`. -/
theorem neg_control_6_buggy_mutable_next_offset_corrupts_advance :
    ¬ ((match buggyDecodeMutableNextOffset compressedTwoNamePacket 20 17 with
        | .ok r => r.nextOffset == 21
        | .err _ => false) = true) ∧
    ((match decodeName compressedTwoNamePacket 17 with
      | .ok r => r.nextOffset == 21 && r.ptrHops == 1
      | .err _ => false) = true) := by
  decide

/-! ## Section 6: Executable `rfl` / `decide` Witnesses -/

/-- ASCII label `"www"`. -/
def lblWww : Label := [119, 119, 119]
/-- ASCII label `"example"`. -/
def lblExample : Label := [101, 120, 97, 109, 112, 108, 101]
/-- ASCII label `"EXAMPLE"` (uppercase for RFC 1035 CI test). -/
def lblEXAMPLE : Label := [69, 88, 65, 77, 80, 76, 69]
/-- ASCII label `"com"`. -/
def lblCom : Label := [99, 111, 109]
/-- ASCII label `"mail"`. -/
def lblMail : Label := [109, 97, 105, 108]
/-- ASCII label `"ns1"`. -/
def lblNs1 : Label := [110, 115, 49]

/-- Witness 1: Uncompressed `www.example.com` round-trips losslessly with `ptrHops = 0`. -/
theorem witness_1_uncompressed_www_example_com :
    let fqdn : Fqdn := [lblWww, lblExample, lblCom]
    let pkt := dummyHdr ++ encodeFqdnUncompressed fqdn
    decodeName pkt 12 =
      .ok { labels := fqdn, nextOffset := 29, ptrHops := 0, wireLen := 17, steps := 4 } := by
  rfl

/-- Witness 2: Multi-name compressed packet (`www.example.com`, `mail.example.com`,
    `ns1.mail.example.com`) exercises 0-, 1-, and 2-hop compression pointers and round-trips
    all 3 FQDNs losslessly. -/
theorem witness_2_compressed_multi_name_roundtrip :
    let f1 : Fqdn := [lblWww, lblExample, lblCom]
    let f2 : Fqdn := [lblMail, lblExample, lblCom]
    let f3 : Fqdn := [lblNs1, lblMail, lblExample, lblCom]
    let res := encodeManyCompressed { buf := dummyHdr, dict := [] } [f1, f2, f3]
    let pkt := res.1.buf
    (match res.2 with
     | [(_, o1), (_, o2), (_, o3)] =>
       (match decodeName pkt o1, decodeName pkt o2, decodeName pkt o3 with
        | .ok r1, .ok r2, .ok r3 =>
          r1.labels == f1 && r1.ptrHops == 0 &&
          r2.labels == f2 && r2.ptrHops == 1 &&
          r3.labels == f3 && r3.ptrHops == 2
        | _, _, _ => false)
     | _ => false) = true := by
  rfl

/-- Witness 3: Case-insensitive compression of `mail.EXAMPLE.com` against `www.example.com`
    emits a 1-hop pointer and round-trips under `fqdnEqCI`. -/
theorem witness_3_compressed_ci_roundtrip :
    let f1 : Fqdn := [lblWww, lblExample, lblCom]
    let f2 : Fqdn := [lblMail, lblEXAMPLE, lblCom]
    let st1 := encodeNameCompressedCI { buf := dummyHdr, dict := [] } f1
    let off2 := st1.buf.length
    let st2 := encodeNameCompressedCI st1 f2
    (match decodeName st2.buf off2 with
     | .ok r => fqdnEqCI r.labels f2 && r.ptrHops == 1 && r.nextOffset == st2.buf.length
     | .err _ => false) = true := by
  rfl

/-- Witness 4: Root domain `""` (`[]`) encodes to `[0]` and decodes with `nextOffset = 13`. -/
theorem witness_4_root_name_roundtrip :
    decodeName (dummyHdr ++ encodeFqdnUncompressed []) 12 =
      .ok { labels := [], nextOffset := 13, ptrHops := 0, wireLen := 1, steps := 1 } := by
  rfl

/-- Witness 5: Self-pointer `0xC0 0x0C` at offset 12 fails closed with `.err .pointerLoop`. -/
theorem witness_5_self_pointer_rejected_loop :
    decodeName selfPtrPacket 12 = .err .pointerLoop := by
  rfl

/-- Witness 6: Forward pointer `0xC0 0x0E` at offset 12 fails closed with `.err .pointerOutOfBounds`. -/
theorem witness_6_forward_pointer_rejected_oob :
    decodeName mutualCyclePacket 12 = .err .pointerOutOfBounds := by
  rfl

/-- Witness 7: Header pointer `0xC0 0x00` at offset 12 fails closed with `.err .pointerOutOfBounds`. -/
theorem witness_7_header_pointer_rejected_oob :
    decodeName hdrPtrPacket 12 = .err .pointerOutOfBounds := by
  rfl

/-- Witness 8: Reserved tag `0x40` fails with `.err .invalidLabel` and truncated pointer `0xC0`
    at packet end fails with `.err .truncated`. -/
theorem witness_8_reserved_tag_and_truncated_ptr_rejected :
    decodeName (dummyHdr ++ [64, 0]) 12 = .err .invalidLabel ∧
    decodeName (dummyHdr ++ [192]) 12 = .err .truncated := by
  decide

/-! ## Section 7: Zero-Trust Kernel Axiom Audits -/

/-- info: 'ZedVerify.DnsWireCompressionPointerAcyclicSound.decodePtrOffset_encodePtrBytes' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.DnsWireCompressionPointerAcyclicSound.decodePtrOffset_encodePtrBytes

/-- info: 'ZedVerify.DnsWireCompressionPointerAcyclicSound.encodeFqdnUncompressed_injective' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.DnsWireCompressionPointerAcyclicSound.encodeFqdnUncompressed_injective

/-- info: 'ZedVerify.DnsWireCompressionPointerAcyclicSound.ptrReachPlus_acyclic' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.DnsWireCompressionPointerAcyclicSound.ptrReachPlus_acyclic

/-- info: 'ZedVerify.DnsWireCompressionPointerAcyclicSound.ptrPathLen_bounded_by_offset' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.DnsWireCompressionPointerAcyclicSound.ptrPathLen_bounded_by_offset

/-- info: 'ZedVerify.DnsWireCompressionPointerAcyclicSound.decodeWalkFuel_fuel_indep' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.DnsWireCompressionPointerAcyclicSound.decodeWalkFuel_fuel_indep

/-- info: 'ZedVerify.DnsWireCompressionPointerAcyclicSound.decodeName_ok_bounds' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.DnsWireCompressionPointerAcyclicSound.decodeName_ok_bounds

/-- info: 'ZedVerify.DnsWireCompressionPointerAcyclicSound.decodeName_uncompressed_roundtrip' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.DnsWireCompressionPointerAcyclicSound.decodeName_uncompressed_roundtrip

/-- info: 'ZedVerify.DnsWireCompressionPointerAcyclicSound.encodeNameCompressed_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.DnsWireCompressionPointerAcyclicSound.encodeNameCompressed_sound

/-- info: 'ZedVerify.DnsWireCompressionPointerAcyclicSound.encodeManyCompressed_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.DnsWireCompressionPointerAcyclicSound.encodeManyCompressed_sound

/-- info: 'ZedVerify.DnsWireCompressionPointerAcyclicSound.encodeNameCompressedCI_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.DnsWireCompressionPointerAcyclicSound.encodeNameCompressedCI_sound

/-- info: 'ZedVerify.DnsWireCompressionPointerAcyclicSound.neg_control_1_buggy_self_pointer_never_terminates' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ZedVerify.DnsWireCompressionPointerAcyclicSound.neg_control_1_buggy_self_pointer_never_terminates

/-- info: 'ZedVerify.DnsWireCompressionPointerAcyclicSound.neg_control_2_buggy_forward_pointer_cycle_never_terminates' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ZedVerify.DnsWireCompressionPointerAcyclicSound.neg_control_2_buggy_forward_pointer_cycle_never_terminates

/-- info: 'ZedVerify.DnsWireCompressionPointerAcyclicSound.neg_control_3_buggy_header_pointer_not_rejected' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ZedVerify.DnsWireCompressionPointerAcyclicSound.neg_control_3_buggy_header_pointer_not_rejected

/-- info: 'ZedVerify.DnsWireCompressionPointerAcyclicSound.neg_control_4_buggy_no_name_len_cap_accepts_over_255' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ZedVerify.DnsWireCompressionPointerAcyclicSound.neg_control_4_buggy_no_name_len_cap_accepts_over_255

/-- info: 'ZedVerify.DnsWireCompressionPointerAcyclicSound.neg_control_5_buggy_no_reserved_tag_check_accepts_0x41' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ZedVerify.DnsWireCompressionPointerAcyclicSound.neg_control_5_buggy_no_reserved_tag_check_accepts_0x41

/-- info: 'ZedVerify.DnsWireCompressionPointerAcyclicSound.neg_control_6_buggy_mutable_next_offset_corrupts_advance' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ZedVerify.DnsWireCompressionPointerAcyclicSound.neg_control_6_buggy_mutable_next_offset_corrupts_advance

end ZedVerify.DnsWireCompressionPointerAcyclicSound
