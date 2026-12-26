/-
  Wave 86 — Zero-Trust Soundness of WASI Preview 1 `fd_write` `ciovec` Linear-Memory
  Slice Bounds Validation and Errno Translation
  (`verify/lean/WasiPreview1FdWriteIovecSound.lean`).

  Standalone, zero-trust Lean 4.36.0 proof:
  - Pure Lean 4 core (`Init`) only — ZERO Mathlib, ZERO external imports.
  - ZERO `sorry`, ZERO `axiom`, ZERO `admit`, ZERO `unsafe`, ZERO `implemented_by`,
    ZERO `partial`, ZERO `native_decide`.

  Proves:
  1. WASI Preview 1 `errno` code injectivity, round-trip bijectivity on canonical codes,
     zero-iff-success characterization, and fail-closed host-OS-to-WASI errno translation
     (never mapping any host failure to `ESUCCESS = 0`, and never aliasing distinct
     canonical POSIX write errors).
  2. Exact unbounded-`Nat` linear-memory bounds validation for the `ciovec` descriptor
     table (`iovsPtr + iovsLen * 8 ≤ memSize`), `nwritten` output word
     (`nwrittenPtr + 4 ≤ memSize`, 4-byte aligned), every payload slice
     (`v.buf + v.bufLen ≤ memSize`), and cumulative `u32` byte total
     (`totalIovecBytes iovs ≤ U32_MAX`) — immune to 32-bit unsigned wraparound.
  3. Little-endian `u32` `nwritten` store/load round-trip and strict linear-memory frame
     isolation (bytes outside `[nwrittenPtr, nwrittenPtr + 4)` are untouched on success;
     entire linear memory is untouched on any validation or host error).
  4. Partial-write loop invariant preservation and strict termination measure (`rem' < rem`)
     matching `emit_write_fd_rt` in `zed/selfhost/stage1_driver/wasm_rt_embed_io.zed`.
  5. Five concrete negative-control counterexample/refutation theorems (32-bit wraparound
     bypass, multi-iovec second-slice OOB, cumulative `u32` overflow, closed/read-only FD,
     and misaligned `nwrittenPtr` + host `EPIPE` translation).

  Aligned with:
  - `zed/backend/wasm_full/wasip1.zed`
  - `zed/backend/wasm_full/wasip1_io.zed`
  - `zed/selfhost/stage1_driver/wasm_rt_embed_io.zed`
-/

namespace WasiPreview1FdWriteIovec

/-! ## 1. Wasm32 / WASI Preview 1 ABI & Linear-Memory Model -/

/-- Maximum unsigned 32-bit integer (`2^32 - 1`). -/
def U32_MAX : Nat := 4294967295

/-- Wasm32 linear-memory address space size (`2^32` bytes). -/
def U32_MOD : Nat := 4294967296

/-- Standard Wasm32 linear-memory page size (64 KiB). -/
def WASM_PAGE_SIZE : Nat := 65536

/-- Core WebAssembly value types used in WASI Preview 1 import signatures. -/
inductive WasmValTy where
  | i32 | i64 | f32 | f64
  deriving DecidableEq, Repr

/-- Core WebAssembly function type signature. -/
structure WasmFuncSig where
  params  : List WasmValTy
  results : List WasmValTy
  deriving DecidableEq, Repr

/-- Canonical `wasi_snapshot_preview1.fd_write(fd, iovs, iovs_len, nwritten) -> errno`. -/
def expectedFdWriteSig : WasmFuncSig :=
  ⟨[.i32, .i32, .i32, .i32], [.i32]⟩

/-- WASI Preview 1 `ciovec` descriptor (8 bytes in linear memory: `buf: u32`, `buf_len: u32`). -/
structure Ciovec where
  buf    : Nat
  bufLen : Nat
  deriving DecidableEq, Repr

/-- Linear memory model: byte capacity `size` and total byte lookup function `readByte`. -/
structure LinearMem where
  size     : Nat
  readByte : Nat → UInt8

/-- File descriptor capabilities in the WASI preview1 FD table. -/
structure FdEntry where
  isOpen   : Bool
  canWrite : Bool
  deriving DecidableEq, Repr

/-- WASI Preview 1 `fd_write` call arguments and module ABI metadata. -/
structure WasiModuleEnv where
  hasMemory  : Bool
  fdWriteSig : WasmFuncSig
  deriving DecidableEq, Repr

/-- Arguments to `wasi_snapshot_preview1.fd_write(fd, iovsPtr, iovsLen, nwrittenPtr)`. -/
structure FdWriteArgs where
  fd          : Nat
  iovsPtr     : Nat
  iovsLen     : Nat
  nwrittenPtr : Nat
  deriving DecidableEq, Repr

/-! ## 2. Canonical WASI Preview 1 `errno` & Host Errno Translation -/

/-- Canonical WASI Preview 1 `errno` values relevant to `fd_write`. -/
inductive WasiErrno where
  | success     -- 0  (ESUCCESS)
  | eagain      -- 6  (EAGAIN / EWOULDBLOCK)
  | ebadf       -- 8  (EBADF)
  | efault      -- 21 (EFAULT)
  | efbig       -- 22 (EFBIG)
  | eintr       -- 27 (EINTR)
  | einval      -- 28 (EINVAL)
  | eio         -- 29 (EIO)
  | enospc      -- 51 (ENOSPC)
  | eoverflow   -- 61 (EOVERFLOW)
  | eperm       -- 63 (EPERM)
  | epipe       -- 64 (EPIPE)
  | enotcapable -- 76 (ENOTCAPABLE)
  deriving DecidableEq, Repr

/-- Canonical numeric encoding per the WASI `snapshot_preview1` specification. -/
def WasiErrno.toCode : WasiErrno → Nat
  | .success     => 0
  | .eagain      => 6
  | .ebadf       => 8
  | .efault      => 21
  | .efbig       => 22
  | .eintr       => 27
  | .einval      => 28
  | .eio         => 29
  | .enospc      => 51
  | .eoverflow   => 61
  | .eperm       => 63
  | .epipe       => 64
  | .enotcapable => 76

/-- Inverse decoder from WASI `errno` numeric code to `WasiErrno`. -/
def WasiErrno.fromCode? : Nat → Option WasiErrno
  | 0  => some .success
  | 6  => some .eagain
  | 8  => some .ebadf
  | 21 => some .efault
  | 22 => some .efbig
  | 27 => some .eintr
  | 28 => some .einval
  | 29 => some .eio
  | 51 => some .enospc
  | 61 => some .eoverflow
  | 63 => some .eperm
  | 64 => some .epipe
  | 76 => some .enotcapable
  | _  => none

/-- Theorem 1 (WASI `errno` Round-Trip): `fromCode? (toCode e) = some e`. -/
theorem wasiErrno_roundtrip (e : WasiErrno) :
    WasiErrno.fromCode? e.toCode = some e := by
  cases e <;> rfl

/-- Theorem 2 (WASI `errno` Code Injectivity): Distinct `WasiErrno` variants never alias. -/
theorem wasiErrno_toCode_injective {e1 e2 : WasiErrno}
    (h : e1.toCode = e2.toCode) : e1 = e2 := by
  have h1 := wasiErrno_roundtrip e1
  have h2 := wasiErrno_roundtrip e2
  rw [h] at h1
  rw [h1] at h2
  injection h2

/-- Theorem 3 (Zero-iff-Success): WASI `errno` code is `0` iff the status is `.success`. -/
theorem wasiErrno_code_zero_iff (e : WasiErrno) :
    e.toCode = 0 ↔ e = .success := by
  constructor
  · intro h
    exact wasiErrno_toCode_injective (e2 := .success) h
  · intro h
    subst h
    rfl

/-- Host OS / POSIX write error conditions returned by the underlying sink. -/
inductive HostWriteErr where
  | badFd
  | notPermitted
  | wouldBlock
  | interrupted
  | brokenPipe
  | noSpace
  | fileTooLarge
  | ioError
  | invalidArg
  | fault
  | overflow
  | unknown (rawCode : Nat)
  deriving DecidableEq, Repr

/-- Fail-closed translation from host OS write errors to canonical WASI Preview 1 `errno`. -/
def translateHostErr : HostWriteErr → WasiErrno
  | .badFd        => .ebadf
  | .notPermitted => .eperm
  | .wouldBlock   => .eagain
  | .interrupted  => .eintr
  | .brokenPipe   => .epipe
  | .noSpace      => .enospc
  | .fileTooLarge => .efbig
  | .ioError      => .eio
  | .invalidArg   => .einval
  | .fault        => .efault
  | .overflow     => .eoverflow
  | .unknown _    => .eio

/-- Theorem 4 (Fail-Closed Host Error Translation): No host error ever translates to `.success`. -/
theorem translateHostErr_never_success (h : HostWriteErr) :
    translateHostErr h ≠ .success := by
  cases h <;> simp [translateHostErr]

/-- Theorem 5 (Non-Zero Errno Code): Every translated host error has a strictly positive code. -/
theorem translateHostErr_code_pos (h : HostWriteErr) :
    0 < (translateHostErr h).toCode := by
  cases h <;> simp [translateHostErr, WasiErrno.toCode]

/-- Zed runtime surface outcome for `fd_write` calls (`emit_write_fd_rt`). -/
inductive ZedWriteOutcome where
  | ok  (nwritten : Nat)
  | err (errno : WasiErrno)
  deriving DecidableEq, Repr

/-- Translates a WASI `errno` code and `nwritten` word into Zed's runtime outcome.
    Unknown non-zero codes fail-closed to `.err .eio`. -/
def decodeWasiWriteResult (errnoCode nwritten : Nat) : ZedWriteOutcome :=
  if errnoCode == 0 then
    .ok nwritten
  else
    match WasiErrno.fromCode? errnoCode with
    | some e => .err e
    | none   => .err .eio

/-- Theorem 6 (Zed Errno Decoding Soundness):
    `decodeWasiWriteResult` returns `.ok nwritten` on `.success` and `.err e` on every
    non-success `WasiErrno`, never conflating a failure with `0` bytes written. -/
theorem decodeWasiWriteResult_sound (e : WasiErrno) (nw : Nat) :
    (e = .success → decodeWasiWriteResult e.toCode nw = .ok nw) ∧
    (e ≠ .success → decodeWasiWriteResult e.toCode nw = .err e) := by
  constructor
  · intro h
    subst h
    rfl
  · intro hne
    unfold decodeWasiWriteResult
    have hnz : e.toCode ≠ 0 := by
      intro hz
      exact hne ((wasiErrno_code_zero_iff e).mp hz)
    have hbeq : (e.toCode == 0) = false := beq_false_of_ne hnz
    rw [hbeq]
    simp [wasiErrno_roundtrip]

/-- Corollary: Decoding a translated host error always produces `.err (translateHostErr he)`. -/
theorem decodeWasiWriteResult_hostErr (he : HostWriteErr) (nw : Nat) :
    decodeWasiWriteResult (translateHostErr he).toCode nw = .err (translateHostErr he) :=
  (decodeWasiWriteResult_sound (translateHostErr he) nw).2 (translateHostErr_never_success he)

/-! ## 3. Linear-Memory Slice Bounds & `ciovec` Array Validation -/

/-- Exact unbounded-`Nat` slice bounds check: `[ptr, ptr + len)` fits within `[0, memSize)`. -/
def sliceInBounds (ptr len memSize : Nat) : Bool :=
  decide (ptr + len ≤ memSize)

/-- Naive 32-bit wrapping addition (modeled to contrast against overflow-safe `Nat` bounds). -/
def addU32Wrap (a b : Nat) : Nat :=
  (a + b) % U32_MOD

/-- 4-byte natural alignment check for `u32` linear-memory pointers (`iovsPtr`, `nwrittenPtr`). -/
def isAligned4 (ptr : Nat) : Bool :=
  decide (ptr % 4 = 0)

/-- Cumulative byte length across a list of `ciovec` descriptors. -/
def totalIovecBytes : List Ciovec → Nat
  | []      => 0
  | v :: vs => v.bufLen + totalIovecBytes vs

/-- Validates module ABI, FD table entry, `iovs` array header, and `nwritten` output pointer. -/
def validateFdWriteHeader
    (env : WasiModuleEnv)
    (fdTable : Nat → Option FdEntry)
    (memSize : Nat)
    (args : FdWriteArgs) : WasiErrno :=
  if !env.hasMemory || env.fdWriteSig != expectedFdWriteSig then
    .einval
  else
    match fdTable args.fd with
    | none => .ebadf
    | some entry =>
      if !entry.isOpen then .ebadf
      else if !entry.canWrite then .enotcapable
      else if !isAligned4 args.nwrittenPtr || !isAligned4 args.iovsPtr then .einval
      else if !sliceInBounds args.nwrittenPtr 4 memSize then .efault
      else if !sliceInBounds args.iovsPtr (args.iovsLen * 8) memSize then .efault
      else .success

/-- Validates every `ciovec` payload slice against `memSize` and checks cumulative `u32` overflow. -/
def validateIovecSlices (memSize : Nat) : List Ciovec → Nat → WasiErrno
  | [], acc =>
    if acc ≤ U32_MAX then .success else .eoverflow
  | v :: vs, acc =>
    if !sliceInBounds v.buf v.bufLen memSize then
      .efault
    else
      validateIovecSlices memSize vs (acc + v.bufLen)

/-- Top-level `ciovec` list validator starting from accumulator `0`. -/
def validateIovecList (memSize : Nat) (iovs : List Ciovec) : WasiErrno :=
  validateIovecSlices memSize iovs 0

/-- Helper: `validateIovecSlices` succeeds iff every slice is in bounds and `acc + total ≤ U32_MAX`. -/
theorem validateIovecSlices_ok_iff (memSize : Nat) (iovs : List Ciovec) (acc : Nat) :
    validateIovecSlices memSize iovs acc = .success ↔
      (∀ v ∈ iovs, v.buf + v.bufLen ≤ memSize) ∧ acc + totalIovecBytes iovs ≤ U32_MAX := by
  induction iovs generalizing acc with
  | nil =>
    simp [validateIovecSlices, totalIovecBytes]
  | cons v vs ih =>
    unfold validateIovecSlices
    by_cases hbd : sliceInBounds v.buf v.bufLen memSize = true
    · have hle : v.buf + v.bufLen ≤ memSize := by
        simpa [sliceInBounds] using hbd
      simp only [hbd, Bool.not_true, Bool.false_eq_true, ↓reduceIte, ih, totalIovecBytes]
      constructor
      · rintro ⟨hall, htot⟩
        refine ⟨?_, ?_⟩
        · intro u hu
          cases hu with
          | head => exact hle
          | tail _ hmem => exact hall u hmem
        · omega
      · rintro ⟨hall, htot⟩
        refine ⟨?_, ?_⟩
        · intro u hmem
          exact hall u (List.mem_cons_of_mem v hmem)
        · omega
    · have hgt : ¬ (v.buf + v.bufLen ≤ memSize) := by
        intro hle
        apply hbd
        simpa [sliceInBounds] using hle
      have hbf : sliceInBounds v.buf v.bufLen memSize = false :=
        Bool.eq_false_iff.mpr hbd
      simp only [hbf, Bool.not_false, ↓reduceIte]
      constructor
      · intro h; cases h
      · rintro ⟨hall, _⟩
        exact absurd (hall v (List.mem_cons_self ..)) hgt

/-- Theorem 7 (`ciovec` Slice Validation Soundness & Completeness):
    `validateIovecList memSize iovs = .success` iff every `ciovec` slice lies within
    `[0, memSize)` and the cumulative byte length fits in `u32` (`≤ U32_MAX`). -/
theorem validateIovecList_ok_iff (memSize : Nat) (iovs : List Ciovec) :
    validateIovecList memSize iovs = .success ↔
      (∀ v ∈ iovs, v.buf + v.bufLen ≤ memSize) ∧ totalIovecBytes iovs ≤ U32_MAX := by
  simpa [validateIovecList] using validateIovecSlices_ok_iff memSize iovs 0

/-- Theorem 8 (Byte-Level No-OOB Read Guarantee):
    If `validateIovecList memSize iovs = .success`, then every byte offset `k < v.bufLen`
    of every `v ∈ iovs` addresses a strictly in-bounds byte `v.buf + k < memSize`. -/
theorem validateIovecList_every_byte_in_bounds (memSize : Nat) (iovs : List Ciovec)
    (hok : validateIovecList memSize iovs = .success) :
    ∀ v ∈ iovs, ∀ k < v.bufLen, v.buf + k < memSize := by
  have ⟨hall, _⟩ := (validateIovecList_ok_iff memSize iovs).mp hok
  intro v hv k hk
  have hle := hall v hv
  omega

/-- Theorem 9 (32-Bit Wraparound Immunity):
    Within a valid 32-bit linear memory (`memSize ≤ U32_MOD`), any slice accepted by
    `sliceInBounds` satisfies `ptr + len ≤ U32_MOD` and never wraps around 32-bit space. -/
theorem sliceInBounds_no_u32_wrap (ptr len memSize : Nat)
    (hmem : memSize ≤ U32_MOD)
    (hok : sliceInBounds ptr len memSize = true) :
    ptr + len ≤ memSize ∧ ptr + len ≤ U32_MOD := by
  have hle : ptr + len ≤ memSize := by simpa [sliceInBounds] using hok
  exact ⟨hle, Nat.le_trans hle hmem⟩

/-! ## 4. Little-Endian `u32` Store/Load, Payload Gathering & `fd_write` Semantics -/

/-- Reads a little-endian `u32` from linear memory at `ptr`. -/
def readU32LE (mem : LinearMem) (ptr : Nat) : Nat :=
  (mem.readByte ptr).toNat +
  (mem.readByte (ptr + 1)).toNat * 256 +
  (mem.readByte (ptr + 2)).toNat * 65536 +
  (mem.readByte (ptr + 3)).toNat * 16777216

/-- Writes a little-endian `u32` value `val` to linear memory at `[ptr, ptr + 4)`. -/
def writeU32LE (mem : LinearMem) (ptr val : Nat) : LinearMem :=
  { size := mem.size
    readByte := fun addr =>
      if addr = ptr then UInt8.ofNat (val % 256)
      else if addr = ptr + 1 then UInt8.ofNat ((val / 256) % 256)
      else if addr = ptr + 2 then UInt8.ofNat ((val / 65536) % 256)
      else if addr = ptr + 3 then UInt8.ofNat ((val / 16777216) % 256)
      else mem.readByte addr }

/-- Theorem 10 (Little-Endian `u32` Round-Trip):
    Writing any `val ≤ U32_MAX` via `writeU32LE` and reading it back via `readU32LE`
    recovers `val` identically. -/
theorem readU32LE_writeU32LE (mem : LinearMem) (ptr val : Nat) (hval : val ≤ U32_MAX) :
    readU32LE (writeU32LE mem ptr val) ptr = val := by
  unfold readU32LE writeU32LE
  dsimp only
  have h0 : (ptr + 1 = ptr) = False := by simp
  have h1 : (ptr + 2 = ptr) = False := by simp
  have h2 : (ptr + 2 = ptr + 1) = False := by simp
  have h3 : (ptr + 3 = ptr) = False := by simp
  have h4 : (ptr + 3 = ptr + 1) = False := by simp
  have h5 : (ptr + 3 = ptr + 2) = False := by simp
  simp only [↓reduceIte, h0, h1, h2, h3, h4, h5]
  have hb0 : (UInt8.ofNat (val % 256)).toNat = val % 256 :=
    UInt8.toNat_ofNat_of_lt (Nat.mod_lt val (by decide))
  have hb1 : (UInt8.ofNat (val / 256 % 256)).toNat = val / 256 % 256 :=
    UInt8.toNat_ofNat_of_lt (Nat.mod_lt (val / 256) (by decide))
  have hb2 : (UInt8.ofNat (val / 65536 % 256)).toNat = val / 65536 % 256 :=
    UInt8.toNat_ofNat_of_lt (Nat.mod_lt (val / 65536) (by decide))
  have hb3 : (UInt8.ofNat (val / 16777216 % 256)).toNat = val / 16777216 % 256 :=
    UInt8.toNat_ofNat_of_lt (Nat.mod_lt (val / 16777216) (by decide))
  rw [hb0, hb1, hb2, hb3]
  unfold U32_MAX at hval
  omega

/-- Theorem 11 (`writeU32LE` Memory Frame Isolation):
    Writing `nwritten` at `[ptr, ptr + 4)` preserves `mem.size` and every byte outside
    `[ptr, ptr + 4)`. -/
theorem writeU32LE_frame (mem : LinearMem) (ptr val addr : Nat)
    (hout : addr < ptr ∨ ptr + 4 ≤ addr) :
    (writeU32LE mem ptr val).readByte addr = mem.readByte addr := by
  unfold writeU32LE
  dsimp only
  have h0 : addr ≠ ptr := by omega
  have h1 : addr ≠ ptr + 1 := by omega
  have h2 : addr ≠ ptr + 2 := by omega
  have h3 : addr ≠ ptr + 3 := by omega
  simp [h0, h1, h2, h3]

/-- Gathers `len` bytes starting at `ptr` from linear memory. -/
def gatherRange (mem : LinearMem) (ptr : Nat) : Nat → List UInt8
  | 0     => []
  | n + 1 => mem.readByte ptr :: gatherRange mem (ptr + 1) n

/-- Lemma: `gatherRange` produces exactly `len` bytes. -/
theorem gatherRange_length (mem : LinearMem) (ptr len : Nat) :
    (gatherRange mem ptr len).length = len := by
  induction len generalizing ptr with
  | zero => rfl
  | succ n ih => simp [gatherRange, ih]

/-- Gathers the concatenated payload bytes of all `ciovec` slices in order. -/
def gatherIovecs (mem : LinearMem) : List Ciovec → List UInt8
  | []      => []
  | v :: vs => gatherRange mem v.buf v.bufLen ++ gatherIovecs mem vs

/-- Theorem 12 (Payload Length Conservation):
    The gathered byte buffer has exact length `totalIovecBytes iovs`. -/
theorem gatherIovecs_length (mem : LinearMem) (iovs : List Ciovec) :
    (gatherIovecs mem iovs).length = totalIovecBytes iovs := by
  induction iovs with
  | nil => rfl
  | cons v vs ih =>
    simp [gatherIovecs, totalIovecBytes, List.length_append, gatherRange_length, ih]

/-- Result of executing WASI Preview 1 `fd_write`. -/
structure FdWriteResult where
  errno    : WasiErrno
  memAfter : LinearMem

/-- Host write oracle abstraction: accepts gathered bytes and either writes `k ≤ bytes.length`
    bytes or fails with a `HostWriteErr`. -/
def HostWriteOracle := List UInt8 → Except HostWriteErr Nat

/-- Well-behaved host write oracle predicate: never reports writing more bytes than supplied. -/
def ValidHostOracle (oracle : HostWriteOracle) : Prop :=
  ∀ bs k, oracle bs = .ok k → k ≤ bs.length

/-- Full executable specification of WASI Preview 1 `fd_write`.
    Validates ABI, FD rights, `nwrittenPtr` & `iovs` array bounds, and all `ciovec` slices
    before invoking the host write oracle. On any error, memory is left untouched. -/
def fdWriteExec
    (env : WasiModuleEnv)
    (fdTable : Nat → Option FdEntry)
    (mem : LinearMem)
    (args : FdWriteArgs)
    (iovs : List Ciovec)
    (oracle : HostWriteOracle) : FdWriteResult :=
  if iovs.length != args.iovsLen then
    { errno := .einval, memAfter := mem }
  else
    let hdrErr := validateFdWriteHeader env fdTable mem.size args
    if hdrErr != .success then
      { errno := hdrErr, memAfter := mem }
    else
      let iovErr := validateIovecList mem.size iovs
      if iovErr != .success then
        { errno := iovErr, memAfter := mem }
      else
        let payload := gatherIovecs mem iovs
        match oracle payload with
        | .error he =>
          { errno := translateHostErr he, memAfter := mem }
        | .ok k =>
          if k ≤ payload.length then
            { errno := .success, memAfter := writeU32LE mem args.nwrittenPtr k }
          else
            { errno := .eio, memAfter := mem }

/-- Helper lemma extracting all header invariants when `validateFdWriteHeader` succeeds. -/
theorem validateFdWriteHeader_ok
    (env : WasiModuleEnv) (fdTable : Nat → Option FdEntry)
    (memSize : Nat) (args : FdWriteArgs)
    (h : validateFdWriteHeader env fdTable memSize args = .success) :
    env.hasMemory = true ∧
    env.fdWriteSig = expectedFdWriteSig ∧
    (∃ e, fdTable args.fd = some e ∧ e.isOpen = true ∧ e.canWrite = true) ∧
    args.nwrittenPtr % 4 = 0 ∧
    args.iovsPtr % 4 = 0 ∧
    args.nwrittenPtr + 4 ≤ memSize ∧
    args.iovsPtr + args.iovsLen * 8 ≤ memSize := by
  unfold validateFdWriteHeader at h
  split at h
  · cases h
  · rename_i hmod
    have hmem : env.hasMemory = true := by
      cases hm : env.hasMemory <;> simp [hm] at hmod ⊢
    have hsig : env.fdWriteSig = expectedFdWriteSig := by
      simp [hmem] at hmod
      exact hmod
    cases hfd : fdTable args.fd with
    | none => simp [hfd] at h
    | some entry =>
      simp only [hfd] at h
      split at h; · cases h
      split at h; · cases h
      split at h; · cases h
      split at h; · cases h
      split at h; · cases h
      rename_i hopen hwrite hal hnw hiov
      have hopen' : entry.isOpen = true := by
        cases ho : entry.isOpen <;> simp [ho] at hopen ⊢
      have hwrite' : entry.canWrite = true := by
        cases hw : entry.canWrite <;> simp [hw] at hwrite ⊢
      have hnwAlign : args.nwrittenPtr % 4 = 0 := by
        simp [isAligned4] at hal; exact hal.1
      have hiovAlign : args.iovsPtr % 4 = 0 := by
        simp [isAligned4] at hal; exact hal.2
      have hnwBd : args.nwrittenPtr + 4 ≤ memSize := by
        simpa [sliceInBounds] using hnw
      have hiovBd : args.iovsPtr + args.iovsLen * 8 ≤ memSize := by
        simpa [sliceInBounds] using hiov
      exact ⟨hmem, hsig, ⟨entry, rfl, hopen', hwrite'⟩, hnwAlign, hiovAlign, hnwBd, hiovBd⟩

/-- Theorem 13 (Error Memory-Untouched Preservation):
    Whenever `fdWriteExec` returns any non-success `WasiErrno`, linear memory is
    completely unmodified (`res.memAfter = mem`). -/
theorem fdWriteExec_err_preserves_mem
    (env : WasiModuleEnv) (fdTable : Nat → Option FdEntry)
    (mem : LinearMem) (args : FdWriteArgs) (iovs : List Ciovec)
    (oracle : HostWriteOracle)
    (herr : (fdWriteExec env fdTable mem args iovs oracle).errno ≠ .success) :
    (fdWriteExec env fdTable mem args iovs oracle).memAfter = mem := by
  unfold fdWriteExec at herr ⊢
  by_cases hlen : (iovs.length != args.iovsLen) = true
  · simp [hlen]
  · simp only [hlen, Bool.false_eq_true, ↓reduceIte] at herr ⊢
    by_cases hhdr : (validateFdWriteHeader env fdTable mem.size args != .success) = true
    · simp [hhdr]
    · simp only [hhdr, Bool.false_eq_true, ↓reduceIte] at herr ⊢
      by_cases hiov : (validateIovecList mem.size iovs != .success) = true
      · simp [hiov]
      · simp only [hiov, Bool.false_eq_true, ↓reduceIte] at herr ⊢
        cases hor : oracle (gatherIovecs mem iovs) with
        | error he => simp
        | ok k =>
          simp only [hor] at herr ⊢
          by_cases hk : k ≤ (gatherIovecs mem iovs).length
          · simp only [hk, ↓reduceIte] at herr
            exact absurd rfl herr
          · simp [hk]

/-- Theorem 14 (`fd_write` Success Soundness):
    Whenever `fdWriteExec` returns `.success`:
    1. The module has memory and the canonical `fd_write` signature;
    2. The target FD is open and writable;
    3. `nwrittenPtr` and `iovsPtr` are 4-byte aligned and in-bounds;
    4. Every `ciovec` slice is in-bounds and `totalIovecBytes iovs ≤ U32_MAX`;
    5. The stored `nwritten` word equals the host-reported byte count `k ≤ totalIovecBytes iovs`;
    6. Every byte outside `[nwrittenPtr, nwrittenPtr + 4)` is unchanged. -/
theorem fdWriteExec_success_sound
    (env : WasiModuleEnv) (fdTable : Nat → Option FdEntry)
    (mem : LinearMem) (args : FdWriteArgs) (iovs : List Ciovec)
    (oracle : HostWriteOracle)
    (hok : (fdWriteExec env fdTable mem args iovs oracle).errno = .success) :
    env.hasMemory = true ∧
    env.fdWriteSig = expectedFdWriteSig ∧
    (∃ e, fdTable args.fd = some e ∧ e.isOpen = true ∧ e.canWrite = true) ∧
    args.nwrittenPtr % 4 = 0 ∧
    args.iovsPtr % 4 = 0 ∧
    args.nwrittenPtr + 4 ≤ mem.size ∧
    args.iovsPtr + args.iovsLen * 8 ≤ mem.size ∧
    (∀ v ∈ iovs, v.buf + v.bufLen ≤ mem.size) ∧
    totalIovecBytes iovs ≤ U32_MAX ∧
    readU32LE (fdWriteExec env fdTable mem args iovs oracle).memAfter args.nwrittenPtr ≤
      totalIovecBytes iovs ∧
    (∀ addr, (addr < args.nwrittenPtr ∨ args.nwrittenPtr + 4 ≤ addr) →
      (fdWriteExec env fdTable mem args iovs oracle).memAfter.readByte addr =
        mem.readByte addr) := by
  unfold fdWriteExec at hok ⊢
  by_cases hlen : (iovs.length != args.iovsLen) = true
  · simp [hlen] at hok
  · simp only [hlen, Bool.false_eq_true, ↓reduceIte] at hok ⊢
    by_cases hhdr : (validateFdWriteHeader env fdTable mem.size args != .success) = true
    · simp only [hhdr, ↓reduceIte] at hok
      simp only [bne_iff_ne, ne_eq] at hhdr
      exact absurd hok hhdr
    · simp only [hhdr, Bool.false_eq_true, ↓reduceIte] at hok ⊢
      by_cases hiov : (validateIovecList mem.size iovs != .success) = true
      · simp only [hiov, ↓reduceIte] at hok
        simp only [bne_iff_ne, ne_eq] at hiov
        exact absurd hok hiov
      · simp only [hiov, Bool.false_eq_true, ↓reduceIte] at hok ⊢
        have hhdrEq : validateFdWriteHeader env fdTable mem.size args = .success := by
          simpa using hhdr
        have hiovEq : validateIovecList mem.size iovs = .success := by
          simpa using hiov
        have ⟨hmem, hsig, hfd, hnwAl, hiovAl, hnwBd, hiovBd⟩ :=
          validateFdWriteHeader_ok env fdTable mem.size args hhdrEq
        have ⟨hSlices, hTot⟩ := (validateIovecList_ok_iff mem.size iovs).mp hiovEq
        cases hor : oracle (gatherIovecs mem iovs) with
        | error he =>
          simp only [hor] at hok
          exact absurd hok (translateHostErr_never_success he)
        | ok k =>
          simp only [hor] at hok ⊢
          by_cases hk : k ≤ (gatherIovecs mem iovs).length
          · simp only [hk, ↓reduceIte]
            have hkTot : k ≤ totalIovecBytes iovs := by
              simpa [gatherIovecs_length] using hk
            have hkU32 : k ≤ U32_MAX := Nat.le_trans hkTot hTot
            refine ⟨hmem, hsig, hfd, hnwAl, hiovAl, hnwBd, hiovBd, hSlices, hTot, ?_, ?_⟩
            · simp only [readU32LE_writeU32LE mem args.nwrittenPtr k hkU32]
              exact hkTot
            · intro addr hout
              exact writeU32LE_frame mem args.nwrittenPtr k addr hout
          · simp only [hk, ↓reduceIte] at hok
            cases hok

/-- Theorem 15 (Faithful Host Errno Propagation):
    When all pre-call validations pass and the host oracle returns `.error he`,
    `fdWriteExec` returns `translateHostErr he` (which is strictly non-zero) and leaves
    linear memory untouched. -/
theorem fdWriteExec_host_err_faithful
    (env : WasiModuleEnv) (fdTable : Nat → Option FdEntry)
    (mem : LinearMem) (args : FdWriteArgs) (iovs : List Ciovec)
    (oracle : HostWriteOracle) (he : HostWriteErr)
    (hlen : iovs.length = args.iovsLen)
    (hhdr : validateFdWriteHeader env fdTable mem.size args = .success)
    (hiov : validateIovecList mem.size iovs = .success)
    (hor : oracle (gatherIovecs mem iovs) = .error he) :
    (fdWriteExec env fdTable mem args iovs oracle).errno = translateHostErr he ∧
    (fdWriteExec env fdTable mem args iovs oracle).errno.toCode ≠ 0 ∧
    (fdWriteExec env fdTable mem args iovs oracle).memAfter = mem := by
  have hres : fdWriteExec env fdTable mem args iovs oracle =
      { errno := translateHostErr he, memAfter := mem } := by
    unfold fdWriteExec
    simp [hlen, hhdr, hiov, hor]
  refine ⟨by rw [hres], ?_, by rw [hres]⟩
  rw [hres]
  exact Nat.ne_of_gt (translateHostErr_code_pos he)

/-! ## 5. Partial-Write Loop Invariant (`emit_write_fd_rt`) -/

/-- State of the Zed WASI partial-write loop (`p`, `rem`, `written`) from
    `zed/selfhost/stage1_driver/wasm_rt_embed_io.zed`. -/
structure WriteLoopState where
  ptr     : Nat
  rem     : Nat
  written : Nat
  deriving DecidableEq, Repr

/-- Loop invariant for writing `[basePtr, basePtr + initLen)` inside `memSize`. -/
def WriteLoopInv (basePtr initLen memSize : Nat) (st : WriteLoopState) : Prop :=
  st.ptr = basePtr + st.written ∧
  st.written + st.rem = initLen ∧
  basePtr + initLen ≤ memSize

/-- One successful partial-write iteration advancing `ptr` by `nw` and shrinking `rem` by `nw`. -/
def writeLoopStep (st : WriteLoopState) (nw : Nat) : WriteLoopState :=
  { ptr := st.ptr + nw, rem := st.rem - nw, written := st.written + nw }

/-- Theorem 16 (Partial-Write Loop Invariant & Termination Measure):
    For any positive partial write `0 < nw ≤ st.rem`:
    1. `WriteLoopInv` is preserved;
    2. The next single-iovec slice `[ptr', ptr' + rem')` stays within `memSize`;
    3. `rem` strictly decreases (`rem' < st.rem`), ensuring loop termination. -/
theorem writeLoopStep_preserves_inv
    (basePtr initLen memSize : Nat) (st : WriteLoopState) (nw : Nat)
    (hinv : WriteLoopInv basePtr initLen memSize st)
    (hpos : 0 < nw) (hle : nw ≤ st.rem) :
    WriteLoopInv basePtr initLen memSize (writeLoopStep st nw) ∧
    (writeLoopStep st nw).ptr + (writeLoopStep st nw).rem ≤ memSize ∧
    (writeLoopStep st nw).rem < st.rem := by
  rcases hinv with ⟨hptr, hsum, hmem⟩
  unfold WriteLoopInv writeLoopStep
  dsimp only
  refine ⟨⟨?_, ?_, hmem⟩, ?_, ?_⟩ <;> omega

/-! ## 6. Master Soundness Theorem -/

/-- Master Theorem (WASI Preview 1 `fd_write` `ciovec` Bounds & Errno Translation Soundness):
    Combines all six core guarantees:
    1. WASI `errno` round-trip & injectivity;
    2. Fail-closed host-error translation (never `ESUCCESS = 0`) and Zed outcome decoding;
    3. `ciovec` slice validation soundness & byte-level no-OOB guarantee;
    4. `fdWriteExec` success bounds, `u32` little-endian `nwritten` round-trip, and frame isolation;
    5. `fdWriteExec` error memory-untouched preservation;
    6. `emit_write_fd_rt` partial-write loop invariant & termination preservation. -/
theorem wasi_preview1_fd_write_iovec_master_sound
    (env : WasiModuleEnv) (fdTable : Nat → Option FdEntry)
    (mem : LinearMem) (args : FdWriteArgs) (iovs : List Ciovec)
    (oracle : HostWriteOracle) :
    (∀ e : WasiErrno, WasiErrno.fromCode? e.toCode = some e) ∧
    (∀ he : HostWriteErr,
      translateHostErr he ≠ .success ∧
      0 < (translateHostErr he).toCode ∧
      decodeWasiWriteResult (translateHostErr he).toCode 0 = .err (translateHostErr he)) ∧
    (validateIovecList mem.size iovs = .success →
      ∀ v ∈ iovs, ∀ k < v.bufLen, v.buf + k < mem.size) ∧
    ((fdWriteExec env fdTable mem args iovs oracle).errno = .success →
      args.nwrittenPtr + 4 ≤ mem.size ∧
      args.iovsPtr + args.iovsLen * 8 ≤ mem.size ∧
      (∀ v ∈ iovs, v.buf + v.bufLen ≤ mem.size) ∧
      totalIovecBytes iovs ≤ U32_MAX ∧
      readU32LE (fdWriteExec env fdTable mem args iovs oracle).memAfter args.nwrittenPtr ≤
        totalIovecBytes iovs ∧
      (∀ addr, (addr < args.nwrittenPtr ∨ args.nwrittenPtr + 4 ≤ addr) →
        (fdWriteExec env fdTable mem args iovs oracle).memAfter.readByte addr =
          mem.readByte addr)) ∧
    ((fdWriteExec env fdTable mem args iovs oracle).errno ≠ .success →
      (fdWriteExec env fdTable mem args iovs oracle).memAfter = mem) ∧
    (∀ basePtr initLen st nw,
      WriteLoopInv basePtr initLen mem.size st → 0 < nw → nw ≤ st.rem →
      WriteLoopInv basePtr initLen mem.size (writeLoopStep st nw) ∧
      (writeLoopStep st nw).rem < st.rem) := by
  refine ⟨wasiErrno_roundtrip, ?_, ?_, ?_, ?_, ?_⟩
  · intro he
    exact ⟨translateHostErr_never_success he,
           translateHostErr_code_pos he,
           decodeWasiWriteResult_hostErr he 0⟩
  · intro hok
    exact validateIovecList_every_byte_in_bounds mem.size iovs hok
  · intro hok
    have ⟨_, _, _, _, _, hnwBd, hiovBd, hSlices, hTot, hRead, hFrame⟩ :=
      fdWriteExec_success_sound env fdTable mem args iovs oracle hok
    exact ⟨hnwBd, hiovBd, hSlices, hTot, hRead, hFrame⟩
  · intro herr
    exact fdWriteExec_err_preserves_mem env fdTable mem args iovs oracle herr
  · intro basePtr initLen st nw hinv hpos hle
    have ⟨hinv', _, hlt⟩ := writeLoopStep_preserves_inv basePtr initLen mem.size st nw hinv hpos hle
    exact ⟨hinv', hlt⟩

/-! ## 7. Concrete Negative-Control Counterexample / Refutation Theorems -/

private def sampleEnv : WasiModuleEnv :=
  { hasMemory := true, fdWriteSig := expectedFdWriteSig }

private def sampleFdTable : Nat → Option FdEntry
  | 0 => some { isOpen := true, canWrite := false }  -- stdin (read-only)
  | 1 => some { isOpen := true, canWrite := true }   -- stdout (writable)
  | 2 => some { isOpen := true, canWrite := true }   -- stderr (writable)
  | _ => none

private def zeroMem (sz : Nat) : LinearMem :=
  { size := sz, readByte := fun _ => 0 }

private def okFullOracle : HostWriteOracle :=
  fun bs => .ok bs.length

/-- Negative Control 1 (32-Bit Wraparound Bypass Refuted):
    A slice at `buf = 0xFFFF_FFF0` with `bufLen = 32` in a 64 KiB memory wraps under naive
    32-bit addition (`addU32Wrap = 16 ≤ 65536`), yet our unbounded-`Nat` validator rejects
    it with `.efault`. -/
theorem neg1_u32_wraparound_bypass_refuted :
    addU32Wrap 4294967280 32 ≤ WASM_PAGE_SIZE ∧
    validateIovecList WASM_PAGE_SIZE [⟨4294967280, 32⟩] = .efault := by
  decide

/-- Negative Control 2 (Second `ciovec` Slice Out-of-Bounds Rejected):
    When the first `ciovec` is valid (`[128, 144) ⊆ [0, 256)`) and the second crosses the
    end of linear memory (`[250, 260) ⊄ [0, 256)`), `fdWriteExec` rejects with `.efault`
    and leaves linear memory untouched. -/
theorem neg2_second_iovec_oob_rejected :
    let iovs : List Ciovec := [⟨128, 16⟩, ⟨250, 10⟩]
    let args : FdWriteArgs := ⟨1, 48, 2, 64⟩
    let mem := zeroMem 256
    validateIovecList 256 iovs = .efault ∧
    (fdWriteExec sampleEnv sampleFdTable mem args iovs okFullOracle).errno = .efault ∧
    (fdWriteExec sampleEnv sampleFdTable mem args iovs okFullOracle).memAfter.readByte 64 = 0 := by
  decide

/-- Negative Control 3 (Cumulative `u32` `nwritten` Overflow Rejected):
    Two slices of length `2^31` each are individually within a 4 GiB linear memory
    (`U32_MOD = 2^32`), yet their sum `2^32 > U32_MAX` would wrap `nwritten` to `0`;
    `validateIovecList` rejects with `.eoverflow`. -/
theorem neg3_cumulative_u32_overflow_rejected :
    let half : Nat := 2147483648
    let iovs : List Ciovec := [⟨0, half⟩, ⟨half, half⟩]
    sliceInBounds 0 half U32_MOD = true ∧
    sliceInBounds half half U32_MOD = true ∧
    validateIovecList U32_MOD iovs = .eoverflow := by
  decide

/-- Negative Control 4 (Closed FD & Read-Only FD Rejected):
    Writing to an unmapped FD (`fd = 9`) returns `.ebadf`; writing to read-only `stdin`
    (`fd = 0`) returns `.enotcapable`; both reject before touching memory. -/
theorem neg4_bad_fd_and_readonly_fd_rejected :
    let iovs : List Ciovec := [⟨128, 8⟩]
    let mem := zeroMem 256
    (fdWriteExec sampleEnv sampleFdTable mem ⟨9, 48, 1, 64⟩ iovs okFullOracle).errno = .ebadf ∧
    (fdWriteExec sampleEnv sampleFdTable mem ⟨0, 48, 1, 64⟩ iovs okFullOracle).errno =
      .enotcapable := by
  decide

/-- Negative Control 5 (Misaligned `nwrittenPtr` & Host `EPIPE` Fail-Closed Translation):
    A misaligned `nwrittenPtr = 65` (`65 % 4 ≠ 0`) is rejected with `.einval`, and a host
    `.brokenPipe` error on a valid call translates to `.epipe` (code `64 ≠ 0`), decoded as
    `.err .epipe` (never `.ok`). -/
theorem neg5_misaligned_ptr_and_host_epipe_refuted :
    let iovs : List Ciovec := [⟨128, 8⟩]
    let mem := zeroMem 256
    let pipeOracle : HostWriteOracle := fun _ => .error .brokenPipe
    (fdWriteExec sampleEnv sampleFdTable mem ⟨1, 48, 1, 65⟩ iovs okFullOracle).errno = .einval ∧
    (fdWriteExec sampleEnv sampleFdTable mem ⟨1, 48, 1, 64⟩ iovs pipeOracle).errno = .epipe ∧
    (fdWriteExec sampleEnv sampleFdTable mem ⟨1, 48, 1, 64⟩ iovs pipeOracle).errno.toCode = 64 ∧
    decodeWasiWriteResult
      (fdWriteExec sampleEnv sampleFdTable mem ⟨1, 48, 1, 64⟩ iovs pipeOracle).errno.toCode 0 =
      .err .epipe := by
  decide

end WasiPreview1FdWriteIovec

/-! ## 8. Kernel Axiom Verification -/

#print axioms WasiPreview1FdWriteIovec.wasi_preview1_fd_write_iovec_master_sound
