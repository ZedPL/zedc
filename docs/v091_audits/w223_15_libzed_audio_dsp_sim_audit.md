# `libzed` v0.9.1 Audit: `src/audio/`, `src/dsp/`, and `src/sim/`

- **Task ID:** `w223_15_libzed_audit_audio_dsp_sim`
- **Target Repository:** `ZedPL/libzed` @ `6ba4047fbce886a7411fea016eaf037419ffe9a0`
- **Compiler Baseline:** `ZedPL/zedc` @ `e66c5a81214c2c67079b8cd8c747d0f20b8186ee`
- **Checker Binary:** `s1_v25` (`zed-stage1 0.9.0`, pure-Zed `x86_64-linux-elf64`)
- **Audit Scope:** `src/audio/` (6 `.zed` files), `src/dsp/` (4 `.zed` files), `src/sim/` (8 `.zed` files) — **18 `.zed` files total**

## 1. Executive Summary & `s1_v25 check` Pass/Fail Counts

All **18/18** `.zed` files across `src/audio/`, `src/dsp/`, and `src/sim/` pass `s1_v25 check` with zero errors, satisfy `<= 500` LOC/file (max 462 LOC) and `<= 110` cols/line (max 110 cols), and maintain `PortCaps = []` (zero `@foreign` declarations or host-I/O leaks).

| Package | `.zed` Files | `s1_v25 check` PASS | `s1_v25 check` FAIL | Max LOC | Max Cols | Findings (H / M / L) |
| --- | ---: | ---: | ---: | ---: | ---: | --- |
| `src/audio/` | 6 | 6 | 0 | 433 | 110 | 4 High, 3 Medium, 0 Low |
| `src/dsp/` | 4 | 4 | 0 | 462 | 109 | 2 High, 3 Medium, 1 Low |
| `src/sim/` | 8 | 8 | 0 | 401 | 110 | 2 High, 3 Medium, 2 Low |
| **Total** | **18** | **18** | **0** | **462** | **110** | **8 High, 9 Medium, 3 Low** |

### Per-File `s1_v25 check` Matrix

| File | Result | LOC | Max Cols |
| --- | --- | ---: | ---: |
| `src/audio/flac_codec_core.zed` | PASS | 398 | 110 |
| `src/audio/flac_frame.zed` | PASS | 364 | 110 |
| `src/audio/flac_frame_sub.zed` | PASS | 197 | 110 |
| `src/audio/wav_riff.zed` | PASS | 433 | 109 |
| `src/audio/tests/flac_tests.zed` | PASS | 420 | 110 |
| `src/audio/tests/wav_riff_tests.zed` | PASS | 185 | 110 |
| `src/dsp/fft_split_radix.zed` | PASS | 462 | 108 |
| `src/dsp/fir_biquad_stft.zed` | PASS | 413 | 108 |
| `src/dsp/dsp_test.zed` | PASS | 199 | 109 |
| `src/dsp/tests/dsp_edge_tests.zed` | PASS | 128 | 100 |
| `src/sim/engine.zed` | PASS | 340 | 108 |
| `src/sim/faults.zed` | PASS | 245 | 107 |
| `src/sim/net_double.zed` | PASS | 322 | 110 |
| `src/sim/parity_driver.zed` | PASS | 159 | 110 |
| `src/sim/shrink.zed` | PASS | 228 | 108 |
| `src/sim/sim_test.zed` | PASS | 345 | 110 |
| `src/sim/tests/sim_coverage_tests.zed` | PASS | 401 | 110 |
| `src/sim/vfs_double.zed` | PASS | 359 | 110 |

*Note on `s1_v25 test` (pure evaluator):* Running `s1_v25 test` against the 6 test files fails inside the pure evaluator due to unsupported evaluator constructs (display literals/lambdas in test blocks, `bitAnd` lookup, struct constructors, and unsupported expression kinds), whereas `s1_v25 check` succeeds cleanly on all 18/18 files.

---

## 2. Security, Taint, Overflow, & Correctness Findings

### 2.1 `src/audio/`

1. **[HIGH] `src/audio/flac_codec_core.zed:158-170, 327` — 64-bit shift overflow & silent bitstream corruption in Rice unary encoding**
   - `flac_write_rice` (line 327) emits a unary quotient `q = flac_ushr(u, k)` in one call: `flac_bw_write(ww, 1, flac_ushr(u, k) + 1)`.
   - `flac_bw_write` (line 161) shifts into a 64-bit `int` accumulator: `bitOr(flac_ushl(bw.acc, n), bitAnd(val, flac_ushl(1, n) - 1))`, where `bw.bits` may already hold up to `7` buffered bits.
   - Whenever `bw.bits + n >= 64` (e.g., `q >= 56` once `k` saturates at `max_k = 14` for 8-bit or `max_k = 30` for 16/24-bit), `shl(1, n)` and `shl(bw.acc, n)` overflow 64-bit width (wrapping shift counts modulo 64 on x86-64) and corrupt the encoded bitstream.
   - `src/audio/tests/flac_tests.zed:138, 164` passes `[100000000, -100000000]` at `bps = 8` (`q = 12207`) to `flac_write_rice` but only checks `r_big_bw.bytes.len >= 0`, masking the corruption without decoding.
   - **Remediation:** Emit unary zero bits in bounded chunks (e.g., `<= 32` bits per `flac_bw_write` call) or switch to RFC 9639 escaped Rice partitions (`#rice1Esc` / `#rice2Esc`) when `q` exceeds a safe threshold.

2. **[HIGH] `src/audio/flac_codec_core.zed:245-290` — Signed 64-bit integer overflow in 24-bit / 25-bit Levinson-Durbin LPC fitting**
   - `flac_fit_lpc` (line 246) downshifts samples by `dn = 4` (`#lpcDownShift`) for `bps > 16`. For 24-bit PCM or 25-bit stereo side channels (`bps = 25`), shifted samples reach $\pm 2^{20}$, products reach $2^{40}$, and across a max block size of `65535` ($\approx 2^{16}$), autocorrelation `r[0]` (line 254) reaches $\approx 2^{56}$.
   - Line 264 (`flac_get_i(r, m + 1) * FLAC_C[#lpcScale]`) and line 277 (`err * (FLAC_C[#lpcScale] - rf * rf / FLAC_C[#lpcScale])`) multiply by `#lpcScale = 4096` ($2^{12}$), reaching $2^{68} > 2^{63} - 1$ and overflowing signed 64-bit `int`.
   - **Remediation:** Dynamically normalize `r` by a right shift derived from `r[0]` (e.g., scaling `r[0]` to `< 2^44`) before running Levinson-Durbin recursion.

3. **[HIGH] `src/audio/flac_frame_sub.zed:124-153` & `src/audio/flac_codec_core.zed:355-364` — Untrusted predictor order vs. `block_size`, unstable LPC overflow, and error-code clobbering**
   - `flac_decode_subframe` (`flac_frame_sub.zed:127-128`) extracts untrusted predictor order `ord` (`0..=4` FIXED, `1..=12` LPC) from the subframe header and calls `flac_read_n_signed(h.br, ord, bps)` **without first checking `ord <= bs`** (e.g., crafted header with `block_size = 1` and LPC order `12`).
   - When LPC header validation fails with `#invalidSubframe` (`flac_frame_sub.zed:133-134`), line 148 still invokes `flac_read_rice(lr.br, bs, ord)`, whose guard (`flac_codec_core.zed:362-363`) overwrites `#invalidSubframe` with `#corruptResidual` (reflected in `src/audio/tests/flac_tests.zed:185-189`).
   - At `flac_frame_sub.zed:152`, `flac_lpc_pred(o, ord + i, lr.cs, lr.sh) + rr.res[i]` does not bound-check reconstructed samples against `[-2^(bps-1), 2^(bps-1)-1]`; an untrusted unstable LPC filter with large residuals can overflow 64-bit `int`.
   - **Remediation:** Fail closed with `#invalidSubframe` when `ord > bs`, short-circuit before `flac_read_rice` when `!(lr.br.err is #ok)`, and verify reconstructed samples remain within the subframe's `bps`-bit signed range.

4. **[MEDIUM] `src/audio/flac_frame.zed:143-153, 218-234` — Overlong UTF-8 frame numbers accepted & unvalidated `rice_order`**
   - `parse_frame_header` (`flac_frame.zed:221-234`) accepts non-canonical overlong 2-byte UTF-8 frame numbers (`0xC0 0x80`..`0xC1 0xBF` decode to `0..127` instead of returning `#invalidHeader`) and rejects valid 3–6 byte RFC 9639 UTF-8 frame numbers (`>= 2048`).
   - `flac_encode_frame` (`flac_frame.zed:143-153`) omits `cfg.rice_order` from `cfg_ok`; out-of-range values (`< 0` or `> 4`) silently fall back to `0` in `flac_frame_sub.zed:91-95` instead of returning `#invalidConfig`.

5. **[MEDIUM] `src/audio/wav_riff.zed:215-240, 256, 309-326` — Unchecked 32-bit RIFF size truncation & silent duplicate chunk overwrite**
   - `build_wav_prefix` (`wav_riff.zed:222-239`) writes `riff_size`, `junk_len`, and `data_bytes` via `push_u32_le` without checking `<= WAV_C[#u32Mask]` (`0xFFFFFFFF`), silently wrapping modulo $2^{32}$ on >4 GiB inputs.
   - `step_riff_chunk` (`wav_riff.zed:317-325`) silently overwrites `st.fmt` or `st.data_off`/`st.data_sz` if a malformed RIFF container contains duplicate `fmt ` or `data` chunks.

### 2.2 `src/sim/`

6. **[HIGH] `src/sim/parity_driver.zed:80, 88, 128` — Boolean XNOR (`==`) instead of conjunction (`&&`) masks simultaneous failures**
   - Three parity checks combine independent predicates with `==` instead of `&&`:
     - Line 80 (`check_schedule_determinism`): `(t1.len == SIM_FIX[#eventCount]) == (sim_trace_digest(t1) == sim_trace_digest(t2))`
     - Line 88 (`check_clock_monotonic`): `(sim_clock_mono(c2) == SIM_FIX[#startMono] + SIM_FIX[#deltaMs]) == sim_clock_wall(c2) < sim_clock_mono(c2)`
     - Line 128 (`check_net_fabric`): `(delivered.len == 1) == (net_double_trace_digest(delivered) != 0)`
   - When both clauses fail (`false == false`), each check returns `true` and reports a false-positive `11111` parity checksum.
   - **Remediation:** Replace `==` with `&&` on lines 80, 88, and 128.

7. **[MEDIUM] `src/sim/engine.zed:92-93` — Out-of-bounds sentinel in `set_ev` wipes the entire event heap**
   - `local set_ev(...) = h.set(i, ev) else #outOfBounds -> @sentinel [];` returns an empty heap `[]` on OOB, silently dropping all pending simulation events (contrast `src/sim/net_double.zed:62-63`, which returns `h` unchanged).

8. **[MEDIUM] `src/sim/vfs_double.zed:312-356` — `used_bytes` quota accounting drift after WAL replay**
   - `vfs_double_recover_wal` replays `wal_durable` records into `durable` (`dur.set(rec.page_id, rec.payload)` at line 335) while passing the unmodified pre-recovery `used_bytes: ub` at line 350. Subsequent `#diskFull` checks (`vfs_double.zed:99, 184`) operate on stale byte counts.

9. **[LOW] `src/sim/net_double.zed:11, 47-52` & `src/sim/shrink.zed:190-221` — Cantor `pair_key` overflow & unbounded `ddmin` verification budget**
   - `pair_key` (`net_double.zed:47-52`) computes `sum * (sum + 1) div 2 + hi`, which overflows signed 64-bit `int` when `a + b >= 2^32`, causing partition-table key collisions; `#pairStride -> 65536` (line 11) is dead/unused.
   - `ddmin_shrink_with_budget` (`shrink.zed:209`) invokes `ddmin_verify_one_minimal(s2, fails)` without passing remaining budget, allowing `eval_count` to exceed `max_evals` by up to `s2.len + 2`.

---

## 3. Floating-Point Precision, NaN Safety, & Units Consistency

### 3.1 `src/dsp/`

1. **[HIGH] `src/dsp/fir_biquad_stft.zed:199-203, 363-365` — `NaN` bypasses `#invalidParam` validation**
   - `fir_lowpass_windowed_sinc` (lines 202–203) rejects via `cutoff_norm <= 0.0 || cutoff_norm >= DSP_MATH[#nyquist]`. Because IEEE-754 comparisons with `NaN` return `false`, `cutoff_norm = NaN` bypasses the guard and produces an array of `NaN` taps.
   - `biquad_freq_response_mag` (line 364) similarly uses `sample_rate <= 0.0 || freq_hz < 0.0 || freq_hz > DSP_MATH[#nyquist] * sample_rate`, letting `NaN` pass through.
   - In contrast, `biquad_params_valid` (lines 229–232) uses negated positive conjunction (`!(sample_rate > 0.0 && freq_hz > 0.0 && freq_hz < 0.5 * sample_rate && q > 0.0)`), which rejects `NaN` but still permits `+Inf` for `sample_rate` and `q`.
   - **Remediation:** Validate all `f64` design parameters using positive finite range checks (`!(x > lo && x < hi)` plus finiteness `x - x == 0.0`).

2. **[HIGH] `src/dsp/fft_split_radix.zed:451-462` & `src/dsp/fir_biquad_stft.zed:151-165` — Silent `NaN` swallowing in max-error and peak-bin reductions**
   - `complex_max_abs_diff` (`fft_split_radix.zed:459-460`) computes `if dr > di then dr else di` and `if d > mx then d else mx`. Any `NaN` bin fails `>` and is silently dropped, allowing a `NaN`-corrupted FFT result to return `0.0` and falsely pass `< 1e-10` parity checks.
   - `stft_peak_bin` (`fir_biquad_stft.zed:162-163`) similarly ignores `NaN` magnitudes via `mag2 > best_mag2`.
   - **Remediation:** Explicitly propagate `NaN` (`if dr != dr || di != di then ...`) in `complex_max_abs_diff` and handle non-finite bins in `stft_peak_bin`.

3. **[MEDIUM] `src/dsp/fir_biquad_stft.zed:199, 243, 263, 282, 306, 363` — Frequency units and parameter-order inconsistency**
   - `fir_lowpass_windowed_sinc(num_taps: int, cutoff_norm: f64)` (line 199) accepts **normalized frequency** in `cycles/sample` (`0.0 < cutoff_norm < 0.5`).
   - `biquad_lowpass`, `biquad_highpass`, `biquad_bandpass`, and `biquad_notch` (lines 243, 263, 282, 306) accept `(sample_rate: f64, freq_hz: f64, q: f64)` in **Hz** with `sample_rate` first.
   - `biquad_freq_response_mag(c: BiquadCoeffs, freq_hz: f64, sample_rate: f64)` (line 363) **reverses the argument order** to `(freq_hz, sample_rate)` with identical `f64` types — a silent argument-swap footgun.

4. **[MEDIUM] `src/dsp/fft_split_radix.zed:401, 439` & `src/dsp/fir_biquad_stft.zed:220, 330-335, 376, 395-413` — Overflow, division-by-zero, and subnormal hazards**
   - `magnitude_spectrum` (`fft_split_radix.zed:439`) computes unscaled `sqrt(r * r + m * m)`, overflowing to `+Inf` for $|r|, |m| > 1.34 \times 10^{154}$ and underflowing to `0.0` below $1.49 \times 10^{-154}$; `signal_energy` (line 401) and `stft_peak_bin` (`fir_biquad_stft.zed:161`) have the same scaling exposure.
   - `biquad_freq_response_mag` (`fir_biquad_stft.zed:376`) divides by `den_re * den_re + den_im * den_im` without a zero guard (unit-circle poles yield `+Inf`/`NaN`).
   - `fir_lowpass_windowed_sinc` (`fir_biquad_stft.zed:220`) computes `1.0 / raw.sum_h` without guarding `raw.sum_h == 0.0`.
   - `biquad_step` (`fir_biquad_stft.zed:330-335`) and `biquad_stream_energy_zero_alloc` (`fir_biquad_stft.zed:395-413`) perform DF2T feedback without flush-to-zero / anti-denormal protection on `(z1, z2)`.

5. **[LOW] `src/dsp/fir_biquad_stft.zed:48-77, 131` — Length-1 window edge values & STFT tail truncation**
   - `hann_window(1)` returns `[0.0]` and `blackman_harris_window(1)` returns `[0.00006]` rather than `[1.0]`.
   - `stft` (`fir_biquad_stft.zed:131`) silently drops up to `hop_size - 1` trailing samples when `signal.len > frame_size` and `(signal.len - frame_size) mod hop_size != 0`.
   - *Verified consistent:* `hann_window(n)` (line 49) correctly uses periodic `2*pi*k/n` (satisfying 50%-overlap COLA), while `fir_lowpass_windowed_sinc` (line 215) correctly uses symmetric `2*pi*k/(num_taps - 1)` for linear-phase FIR design. Forward FFT uses unit scaling and both `ifft_radix2` and `ifft_split_radix` consistently normalize by `1.0 / f64(n)`.

### 3.2 `src/audio/` and `src/sim/` Units Verification

- **`src/audio/`:** Pure integer PCM (`int`, `sample_rate` in Hz, `bits_per_sample` in bits); zero floating-point arithmetic.
- **`src/sim/`:** Pure integer discrete-event simulation (`mono_ms`, `wall_offset_ms`, `due_ms`, `at_ms`, `delay_ms`, `deliver_ms`, `up_to_ms` all consistently in milliseconds; `fault_rate_ppm` in `0..=1_000_000` ppm; `sector_size`/`max_disk_bytes`/`used_bytes` in bytes); zero floating-point arithmetic. SplitMix64 (`src/sim/faults.zed:191-197`) relies on logical right shift `shr` (verified distinct from `IR[#sar]` in `zedc` x64 lowering).

---

## 4. Packed Array Usage & Perceus RC / Algorithmic Audit

Under Zed v0.9.1 (`docs/MEMORY_MODEL.md` §3.4), Option A packed primitives (`[int[0..=255]]`/`[u8]` = 1 B, `[i16]` = 2 B, `[i32]`/`[f32]` = 4 B, `[f64]`/`[int]` = 8 B, `elem_rc = 0`), Hurwitz arrays (`[complex(T)]`), and `@unboxed` flat structs eliminate per-element heap boxing and unlock 4-ISA `[f32]` SIMD auto-vectorization.

### 4.1 RC & Algorithmic Findings

1. **[HIGH] `src/sim/engine.zed:176-188` & `src/sim/net_double.zed:126-136, 276-281` — `O(N)` full-array copy on every min-heap `pop` causes `O(N^2)` scheduling/delivery**
   - Both `sim_queue_pop` (`engine.zed:184`) and `net_heap_pop` (`net_double.zed:132`) claim `O(log N)` in doc comments, but rebuild an `n - 1` element array via `for i in 0..<n - 1` on every pop.
   - Draining `N` events in `sim_engine_gen_schedule` (`engine.zed:302-312`) or `net_double_deliver_due` (`net_double.zed:269-287`) is therefore **$O(N^2)$ time and $O(N^2)$ heap allocation**.
   - Additionally, `net_double_deliver_due` (`net_double.zed:276-278`) pops (copying `n - 1` packets) before checking `pkt.deliver_ms > up_to_ms`, wasting an `O(N)` copy whenever the next packet is not yet due.
   - **Remediation:** Swap root with `n - 1` in-place (`RC == 1`) and pop/truncate the trailing slot in `O(1)` before sifting down, and peek `q[0].deliver_ms` before popping in `net_double_deliver_due`.

2. **[HIGH] `src/audio/flac_frame_sub.zed:149-153` & `src/audio/flac_frame.zed:122, 196` — Perceus RC aliasing / potential `O(N^2)` COW copy**
   - `flac_decode_subframe` (`flac_frame_sub.zed:152`) executes `o' = o.push(flac_lpc_pred(o, ord + i, lr.cs, lr.sh) + rr.res[i])`, passing the accumulator `o` to `flac_lpc_pred` in the same expression that mutates `o`. If `flac_lpc_pred` retains `xs` across evaluation, `o` enters `.push(...)` with `RC == 2`, triggering an $O(N^2)$ copy-on-write per decoded sample.
   - Similarly, `flac_frame.zed:122` (`flac_bw_write(w5, flac_crc8(w5.bytes, ...), 8)`) and `flac_frame.zed:196` (`flac_bw_write(wa, flac_crc16(wa.bytes, ...), 16)`) read `.bytes` while consuming the enclosing `BitWriter` in the same call expression.
   - **Remediation:** Bind `pred = flac_lpc_pred(o, ...)` and `crc = flac_crc16(wa.bytes, ...)` in separate preceding statements so borrow lifetimes end strictly before `o.push(...)` / `flac_bw_write(...)`.

3. **[MEDIUM] `src/sim/net_double.zed:141-144, 280` — Unnecessary full-array copy in `corrupt_payload` & unbounded `delivered` log**
   - `corrupt_payload` (`net_double.zed:141-144`) allocates a new `plen`-element array via `for` comprehension instead of mutating index `idx` in place via `payload.set(idx, ...)`.
   - `net_double_deliver_due` (`net_double.zed:280`) pushes every delivered `NetPacket` into both `batch` and an unbounded `net.delivered` array (`RC >= 2` on every packet and payload).

4. **[MEDIUM] `src/dsp/fft_split_radix.zed:151-153` — Redundant `O(N log N)` trig evaluations in `radix2_stage`**
   - `radix2_stage` recomputes `cos(ang)` and `sin(ang)` inside the inner loop for every `base` block rather than hoisting twiddle factors per stage (`O(N)` total trig calls).

### 4.2 Packed Array Usage Summary by Package

| Package | Current Array Types | Packed Status | Concrete Gaps & Recommendations |
| --- | --- | --- | --- |
| `src/audio/` | `[int]` for all byte buffers (`wav_riff.zed:155, 244, 331`; `flac_codec_core.zed:117, 120`) and PCM samples (`wav_riff.zed:101`; `flac_frame.zed:50`) | **Under-packed** (8 B/elem for 1 B bytes and 1–4 B PCM) | Use Option A 1-byte `[int[0..=255]]`/`[u8]`/`Bytes` for wire byte streams (8x memory reduction, eliminates per-read `bitAnd(..., 255)`) and depth-appropriate packed `[i16]`/`[i32]` buffers for PCM samples (2x–4x reduction). |
| `src/dsp/` | `[f64]` SoA in `ComplexBuf` (`fft_split_radix.zed:11`); `[ComplexBuf]` in `StftResult.frames` (`fir_biquad_stft.zed:27`) | **Partially packed** (`[f64]` is Option A 8 B packed, `elem_rc = 0`) | Add a packed `[f32]` (`S1_ARR_AUX_PACKED_F32`) path to unlock v0.9.1 4-ISA SIMD (`f32x4` NEON / `f32x8` AVX2 / RVV / WASM128); flatten `StftResult.frames` into contiguous packed `[f64]` (`num_frames * frame_size`) to eliminate `2 * num_frames + 1` heap allocations; evaluate Hurwitz `[complex(f64)]` where AoS locality helps. |
| `src/sim/` | `[int]` for wire/disk byte payloads (`net_double.zed:27`; `vfs_double.zed:27, 33, 34`); boxed `[SimScheduledEvent]` (`engine.zed:46`), `[FaultEvent]` (`engine.zed:54`) | **Under-packed** (8 B/byte payloads; heap-boxed scalar event structs) | Use 1-byte packed `[int[0..=255]]`/`[u8]`/`Bytes` for `NetPacket.payload`, `WalRecord.payload`, and VFS pages (8x memory reduction); mark pure-scalar `SimScheduledEvent` (`engine.zed:36`) and `FaultEvent` (`faults.zed:81`) `@unboxed` so heap/trace arrays pack flat inline (`elem_rc = 0`). |

---

## 5. Hygiene & Compliance Verification

- **`PortCaps = []`:** Verified across all 18 `.zed` files (zero `@foreign` declarations, zero filesystem/network/process syscalls).
- **LOC & Column Limits:** 18/18 files `<= 500` LOC (max 462 LOC) and `<= 110` cols (max 110 cols).
- **Forbidden Tokens:** Zero occurrences of forbidden legacy repo names, host paths, or non-ZedPL identifiers across all 18 audited files and this audit report.
