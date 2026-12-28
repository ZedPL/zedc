# v0.9.1 Pre-Release Audit: `libzed` DataFrame, Charting & Bench-Charts (`w223_11`)

- **Target Repository:** `ZedPL/libzed` at commit `6ba4047`
- **Audited Scope:** `src/dataframe/`, `src/charting/`, `src/bench_charts/`
- **Compiler Binary:** `s1_v25` (`zed-stage1 0.9.0`, pure-Zed `x86_64-linux-elf64`, SHA-256 `f4f59a856d79918215739ae9d3b6d11b649821f2eb19b015d16f81a93b17e208`)
- **Audit Dimensions:** `s1_v25 check` compliance, NaN/Inf/empty-column edge cases, allocation efficiency, and security/taint/RC invariants.

## 1. `s1_v25 check` & Static Hygiene Summary

Every `.zed` source, test, driver, and PMU benchmark file across all three audited packages passed `s1_v25 check` with exit code `0` and complied with the `<= 500` LOC per file and `<= 110` column limits. All 39 production modules declare `PortCaps = []` (pure, zero-IO).

| Package | `.zed` Files | `s1_v25 check` PASS | `s1_v25 check` FAIL | Total LOC | Files > 500 LOC | Lines > 110 Cols |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| `src/dataframe/` | 26 | 26 | 0 | 8,373 | 0 | 0 |
| `src/charting/` | 31 | 31 | 0 | 9,778 | 0 | 0 |
| `src/bench_charts/` | 8 | 8 | 0 | 2,673 | 0 | 0 |
| **Total** | **65** | **65** | **0** | **20,824** | **0** | **0** |

Spot-checking `s1_v25 check --deny-warnings` (e.g. `src/dataframe/types.zed`: `ok: functions=180 structs=8 consts=40 blocks=1771 insts=8717 cryptosafe=0 main=false`) confirmed zero compiler warnings.

## 2. Security, Taint, DoS & RC Findings

### SEC-01 [CRITICAL] Unbounded `u32` Row-Count Allocation (OOM DoS) in Arrow IPC Decoder
- **Location:** `src/dataframe/wire_arrow.zed:123-127`, `src/dataframe/wire_arrow.zed:196`
- **Details:** `decode_arrow_col_body` loops `r < n_rows` to allocate `flags: [bool]` using untrusted `n_rows = wire_u32_le(b, WIRE_CFG[#offRows])` (up to `4,294,967,295`) **before** verifying `p_data + n_rows * elem_size <= b.len` (lines 129, 137, 145, 159) or verifying that the validity bitmap slice `[bm_pos, p_data)` contains at least `ceil(n_rows / 60) * 8` bytes. A crafted ~40-byte `ARW1` payload with a valid CRC-32 and `n_rows = 0xFFFFFFFF` triggers multi-gigabyte OOM / CPU exhaustion before `#truncated` is ever returned.
- **Remediation:** Validate bitmap word count (`nw >= ceil(n_rows / 60)`) and column payload bounds against `b.len` before entering any allocation loop.

### SEC-02 [CRITICAL] Unbounded `cnt` Allocation & Silent OOB Zero-Reads in Parquet Page Decoder
- **Location:** `src/dataframe/wire_parquet.zed:232-276`
- **Details:** `decode_parquet_pages_loop` reads untrusted `cnt = wire_u32_le(b, p)` (up to `2^32 - 1`) and `nw = wire_u32_le(b, body_p)` without validating that `dp + cnt * elem_size <= body_p + blen` or `nw * 8 >= ceil(cnt / 60) * 8`. A tiny valid-CRC page (`blen = 4`, `cnt = 0xFFFFFFFF`) causes unbounded `flags`/`iv`/`fv`/`bv`/`sv` heap growth (OOM DoS) while `codec_bytes_get_u8` silently returns `0` past `b.len`.
- **Remediation:** Reject any page where `dp > body_p + blen`, `nw < ceil(cnt / 60)`, or `dp + cnt * elem_size > body_p + blen` with `#truncated` before allocating.

### SEC-03 [HIGH] Missing Checksum/Version/Bounds Validation in Zero-Copy Fused Wire Scans
- **Location:** `src/dataframe/wire_arrow.zed:247-295` (`arrow_fused_scan_int`), `src/dataframe/wire_parquet.zed:404-471` (`parquet_fused_scan_int`)
- **Details:**
  - `arrow_fused_scan_int` skips both header version (`offVer`) and CRC-32 (`offCrc`) verification, and reads `foff`, `aoff`, `fk_pos`, and `ak_pos` (lines 255-259) without checking that those offsets lie within `b.len`. On a truncated buffer, `codec_bytes_get_u8(b, fk_pos)` returns `0`, which silently matches `#colInt` (`0`) at line 259.
  - `parquet_fused_scan_int` skips `offVer` and per-page CRC-32 checks, never bounds-checks `fp + pageHdr <= b.len` or `f_body + f_blen <= b.len`, and loops `n_pages` and `cnt` times directly from untrusted `u32` fields (CPU DoS via `n_pages = 0xFFFFFFFF` on a 32-byte `PAR1` frame).
- **Remediation:** Validate header version, offset table bounds, column/page bounds, and checksums (or document an explicit `_unchecked` suffix for trusted-buffer callers while enforcing bounds on `b.len`).

### SEC-04 [HIGH] Byte-Offset Passed to Codepoint-Indexed `Utf8String.slice` (UTF-8 Corruption)
- **Location:** `src/dataframe/codec_csv.zed:68`, `src/dataframe/codec_csv.zed:372,377`, `src/dataframe/codec_json.zed:97`, `src/dataframe/codec_json.zed:425,432`, `src/dataframe/format.zed:140`
- **Details:** `Utf8String.slice(lo, hi)` is codepoint-indexed (confirmed by `src/charting/svg.zed:35-53` and `src/bench_charts/json_records.zed:79-115`), whereas `s.byte_len` and `s.byte_at(i)` are byte-indexed. In `parse_quoted_field`, `csv_escape_field`, `parse_json_str`, `json_escape_str`, and `df_trim_ascii`, byte offsets are passed directly to `s.slice(...)`. Any multi-byte UTF-8 string containing quotes, backslashes, delimiters, or trailing whitespace suffers silent truncation, character duplication, or offset drift.
- **Remediation:** Track both byte index `bi` and codepoint index `ci` (mirroring `src/charting/svg.zed:35-53` and `src/bench_charts/report_md.zed:191-236`) whenever slicing UTF-8 runs.

### SEC-05 [MEDIUM] `Scene2D` Group-Cycle Infinite Recursion / OOM DoS in SVG Renderer
- **Location:** `src/charting/svg.zed:272-339` (`render_svg_walk_rec`)
- **Details:** `render_svg_walk_rec` traverses `SceneNode.#group(children: [int])` with an explicit DFS stack but maintains no visited-node bitset or depth limit. A cyclic `Scene2D` graph (where a group references itself or an ancestor) loops forever pushing `<g ...>` strings into `out` until OOM.
- **Remediation:** Cap traversal depth (e.g. `<= 64`) or maintain a visited-group mask so cyclic scenes fail closed cleanly.

### SEC-06 [MEDIUM] Non-RFC-8259 Control-Char Escaping & Bare `NaN`/`inf` in JSON Serialization
- **Location:** `src/dataframe/codec_json.zed:412-435` (`json_escape_str`), `src/dataframe/codec_json.zed:441` (`json_format_cell`)
- **Details:**
  - `json_escape_str` only escapes `"`, `\`, `\n`, `\r`, and `\t`, leaving control bytes `0x00..=0x1F` (such as `\b`, `\f`, NUL) unescaped in violation of RFC 8259 Section 7.
  - `json_format_cell` serializes `#colFloat` via `df_f64_to_str`, emitting bare `NaN`, `inf`, and `-inf`, which are illegal JSON tokens and break round-trip parsing.
- **Remediation:** Emit `\u00XX` for remaining `0x00..=0x1F` bytes and serialize non-finite `f64` values as `null` (or a configurable policy).

### SEC-07 [LOW] URI Scheme Filter Bypass via Control Chars in Markdown URL Sanitizer
- **Location:** `src/bench_charts/report_md.zed:171-189` (`sanitize_md_url`)
- **Details:** `sanitize_md_url` strips only leading ` `, `\t`, `\n`, and `\r` before checking `javascript:`, `vbscript:`, and `data:`. Leading or embedded ASCII control bytes (`0x00..=0x1F`, e.g. `\x01javascript:` or `java\tscript:`) bypass `starts_with_ci`, and some downstream Markdown/HTML engines strip control characters prior to scheme dispatch.
- **Remediation:** Reject any URL containing bytes `< 0x20` (or strip all `<= 0x20` bytes before scheme validation).

### SEC-08 [LOW] NUL-Byte Key Collision & Empty-String Key Loss in `df_pivot`
- **Location:** `src/dataframe/reshape.zed:371-375`, `src/dataframe/reshape.zed:398`
- **Details:** `build_pivot_table` joins row and pivot keys with `rk ++ "\0" ++ pk` (allowing key collisions when values contain `\0`, unlike length-prefixed `types.zed:472`) and skips any row where `rk == ""` or `pk == ""` (line 373), conflating valid empty-string keys with `#missing`.
- **Remediation:** Encode composite keys with length prefixes (`len:str`) and gate on `#missing` directly rather than `!= ""`.

### RC / Memory-Safety Audit Note
All 39 production modules are pure Zed (`PortCaps = []`) with no raw pointers, no FFI, and no manual RC manipulation. In-place `RC = 1` buffer reuse in `src/dataframe/sort.zed:199-208` (`cur`/`buf` swap) and `src/charting/stats.zed:143-149` (`hist_bin_rec`) follows linear single-owner threading cleanly.

## 3. NaN, Inf & Empty-Column Edge-Case Findings

### EDGE-01 [HIGH] Permanent NaN/Inf Window Poisoning & One-Pass Variance Cancellation
- **Location:** `src/dataframe/window.zed:23-67` (`rolling_sum_mean_std`), `src/dataframe/window.zed:164-211` (`col_expanding`)
- **Details:**
  - `rolling_sum_mean_std` maintains sliding `sum` and `sum_sq` by subtracting leaving values (`s1 - v`, `sq1 - v * v`, line 41). A single `NaN` or `+/-Inf` permanently poisons `sum` and `sum_sq` for every subsequent window in the column even after the bad row exits (`NaN - NaN = NaN`, `Inf - Inf = NaN`).
  - Both `rolling_sum_mean_std` (line 54) and `col_expanding` (line 201) use one-pass `sq - n * mean * mean`, which suffers catastrophic cancellation for large-offset series (clamping negative variance to `0.0`).
- **Remediation:** Track a non-finite counter per window (recomputing the window sum on exit when the counter drops to `0`) and use Welford's online algorithm or windowed two-pass variance.

### EDGE-02 [HIGH] Order-Dependent NaN Handling in GroupBy, Rolling, and Expanding Min/Max
- **Location:** `src/dataframe/groupby.zed:247-253` (`stream_group_one`), `src/dataframe/window.zed:112` (`rolling_min_max`), `src/dataframe/window.zed:182-183` (`col_expanding`)
- **Details:**
  - In `stream_group_one` and `col_expanding`, if the first valid value (`cnt == 0`) is `NaN`, `acc` becomes `NaN` and every later `v < acc` / `v > acc` evaluates `false` (returning `NaN`). If a later value is `NaN`, it is silently ignored.
  - In `rolling_min_max`, `back_v <= v` / `back_v >= v` is `false` whenever either operand is `NaN`, allowing `NaN` to lodge in the monotonic deque and block eviction of dominated values.
- **Remediation:** Explicitly define and enforce IEEE-754 `minNum`/`maxNum` (skip non-finite) or consistent NaN-propagation across all three kernels.

### EDGE-03 [HIGH] NaN/Inf Miscounted into Bin 0 and Unfiltered in Charting Statistical Kernels
- **Location:** `src/charting/stats.zed:51,59` (`sort_f64`), `stats.zed:100-116` (`mean_f64`/`std_f64`), `stats.zed:122` (`quantile_sorted`), `stats.zed:145` (`compute_histogram`), `stats.zed:184` (`silverman_bandwidth`), `stats.zed:266` (`compute_boxplot`), `stats.zed:334-346` (`compute_ols`), `stats.zed:352` (`ols_ci_half`)
- **Details:**
  - `compute_histogram` ignores non-finite values in `min_max_f64`, but `hist_bin_rec` (line 145) passes every `xs[i]` to `f64_floor_int`, which returns `0` for `NaN` and `+/-Inf` (`src/charting/scale.zed:68`)—silently dumping all `NaN`/`Inf` samples into bin `0`.
  - `sort_f64` uses `lv <= rv` instead of `f64_total_cmp`, breaking sort order on `NaN`.
  - `silverman_bandwidth` (line 184) checks `h < eps` (which is `false` for `NaN`), propagating `NaN` bandwidth into `compute_kde`.
  - `compute_ols` (line 342) checks `syy > eps` (which is `false` for `NaN`), returning a bogus `r_squared: 1.0` on NaN-poisoned input.
  - `quantile_sorted` (line 122) does not guard `p` against `NaN`.
- **Remediation:** Filter non-finite inputs once at the entry of statistical kernels (matching `min_max_f64`), use `f64_total_cmp` in `sort_f64`, and guard `NaN` in `silverman_bandwidth`, `quantile_sorted`, and `compute_ols`.

### EDGE-04 [MEDIUM] Unguarded `scale_pad_domain` and `fmt_f64` Large-Magnitude Clamping
- **Location:** `src/charting/scale.zed:306-319` (`scale_pad_domain`), `src/charting/scale.zed:344-360` (`fmt_f64`)
- **Details:**
  - `scale_pad_domain` does not sanitize `lo`/`hi` with `finite_or`, returning `(NaN, NaN)` or `(-Inf, Inf)` when given non-finite bounds.
  - `fmt_f64(x, decimals)` multiplies `x * 10^decimals` before `f64_floor_int`, which clamps at `10^12` (`scale.zed:69`). Values with `|x| > 10^(12 - decimals)` (e.g. `fmt_f64(1e10, 4)`) silently clamp and print wrong numbers (`"100000000"`).
- **Remediation:** Guard `lo`/`hi` with `finite_or` in `scale_pad_domain` and fall back to scientific notation or reduced precision when `|x| * 10^decimals >= 1e12`.

### Empty-Column Behavior Summary
Empty DataFrames and zero-row columns (`n_rows == 0`) are generally handled cleanly: `groupby.zed` returns `#missing` on 0-count groups, `sort.zed:196` fast-paths `n <= 1`, `codec_csv.zed:389` returns `""` for 0 columns, `bench_charts/loader.zed:117` fails closed with `#malformedRow` on `n == 0`, and `charting/stats.zed` guards `xs.len == 0` in `min_max_f64`, `mean_f64`, `std_f64`, `quantile_sorted`, `compute_histogram`, `compute_ecdf`, `compute_boxplot`, `compute_ols`, and `group_summary`.

## 4. Allocation Efficiency Findings

### PERF-01 [HIGH] Per-Byte String Allocation & Non-ASCII Mangling in `wire_read_str`
- **Location:** `src/dataframe/wire_common.zed:127-134`
- **Details:** `wire_read_str` allocates one `Utf8String` per byte via `out.push(ascii_format_byte(...))` and then calls `frags.concat("")`. Decoding a 1 MB string column performs `> 1,000,000` temporary string allocations and mangles multi-byte UTF-8 sequences via `ascii_format_byte`.
- **Remediation:** Decode byte slices directly into `Utf8String` in a single `O(slen)` pass with UTF-8 validation.

### PERF-02 [HIGH] `O(N^2)` Non-ASCII Rescanning in `bench_charts/json_records.zed`
- **Location:** `src/bench_charts/json_records.zed:79-115` (`slice_b`)
- **Details:** When a JSON payload contains even one non-ASCII character (`s.len != s.byte_len`), every call to `slice_b(s, lo, hi)` rescans UTF-8 codepoints starting from byte `0`, turning linear JSON parsing into `O(N^2)` CPU time.
- **Remediation:** Track `(bi, ci)` incrementally in the parser state instead of rescanning from `0`.

### PERF-03 [MEDIUM] Unbounded `O(n)` Monotonic Deque Growth in `rolling_min_max`
- **Location:** `src/dataframe/window.zed:87-126`
- **Details:** `dq_idx` and `dq_val` only advance an integer `head` cursor and never compact or wrap as a ring buffer. For a small `window` over `n` rows, peak heap memory is `O(n)` instead of `O(window)`.
- **Remediation:** Use a fixed-size `window`-element ring buffer or periodically compact when `head * 2 >= dq_idx.len`.

### PERF-04 [MEDIUM] Dead `Map` Allocation in `build_pivot_table`
- **Location:** `src/dataframe/reshape.zed:360-364,377`
- **Details:** `build_pivot_table` constructs `row_pos: Map(Utf8String, int)` over all `row_keys` and immediately discards it (`_ = row_pos;`), wasting `O(R)` heap allocations on every pivot.
- **Remediation:** Remove the dead `row_pos` map construction.

### PERF-05 [LOW] Redundant Full-Array Struct Reconstruction in `load_bench_json`
- **Location:** `src/bench_charts/loader.zed:176-191`
- **Details:** `load_bench_json` copies every `JsonBenchRow` field-by-field into a new `[BenchRecord]` array because `json_records.zed` duplicates the `BenchRecord` struct definition.
- **Remediation:** Share `BenchRecord` between `loader.zed` and `json_records.zed` to eliminate the extra `O(n)` copy.

### PERF-06 [LOW] `O(n * k)` Linear Deduplication in `unique_series` / `unique_hues`
- **Location:** `src/bench_charts/charts.zed:131-143`, `src/charting/plots_rel.zed:49-67`
- **Details:** Both functions deduplicate series/hue labels via nested linear scans (`O(n * k)`). Acceptable for small `k <= 16` palettes, but degrades to `O(n^2)` on high-cardinality categorical columns.
- **Remediation:** Use `Map(Utf8String, bool)` (as in `src/dataframe/reshape.zed:285-296`) if high-cardinality series are supported.

## 5. Positive Controls & Verified Strengths

- **Strict XML Escaping in SVG Emission:** `src/charting/svg.zed` routes every user-controlled string attribute (`fill`, `stroke`, `dash_array`, `font_weight`, `content`, `id`, `d`, `title`, `description`, `background`) through UTF-8-aware `xml_escape`, preventing SVG/XSS attribute injection.
- **Zero-IO Purity & Hygiene:** All 39 production files declare `PortCaps = []`, stay within `<= 500` LOC and `<= 110` columns, and pass `s1_v25 check` cleanly (`65/65` PASS).
- **Linear String Builders:** `codec_csv.zed`, `codec_json.zed`, `svg.zed`, and `report_md.zed` consistently collect chunks in arrays and join via `.concat(sep)` rather than quadratic string concatenation in loops.
- **Fail-Closed Benchmark Ingestion:** `bench_charts/loader.zed` and `bench_charts/charts.zed` (`sanitize_f64s`, `sanitize_matrix`, `is_pos_finite`) enforce positive finite timings and sanitize non-finite plot inputs before rendering.
