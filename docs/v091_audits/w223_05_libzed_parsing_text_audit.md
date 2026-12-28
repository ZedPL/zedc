# `libzed` Audit: `src/parsing/` and `src/text/` (Regex Taint Sinks, UTF-8 Boundary Safety, RC & `s1_v25 check`)

- **Task ID:** `w223_05_libzed_audit_parsing_regex_taint`
- **Audited Repository:** `ZedPL/libzed` at commit `406dda991c5f037c3546b7e60be1d6ab21d0787d`
- **Compiler / Checker:** `s1_v25` (`zed-stage1 0.9.0`, pure-zed `x86_64-linux-elf64`)
- **Scope:** All `13` `.zed` source and test files (`3,970` lines total) under `src/parsing/` (`5` files) and `src/text/` (`8` files)
- **Manifest Capabilities:** `src.parsing.*` and `src.text.{text,diag}` hold `PortCaps = []` (zero ambient capabilities); `src.text.log` is granted `stdio, clock, log` in `zed.manifest`.

---

## Executive Summary

| Audit Dimension | Result | Summary |
| :--- | :--- | :--- |
| **`s1_v25 check` cleanliness** | **13 / 13 PASS (0 FAIL)** | `0` errors across all 13 files; `4` `W_UNCALLED_TEST_FN` warnings in `src/parsing/tests/regex_coverage_tests.zed`. |
| **`s1_v25 fmt --check` (hygiene)** | **9 / 13 PASS (4 drift)** | All 5 `src/parsing/` files pass; 4 `src/text/` files have formatting drift. |
| **Regex Pattern Taint Sinks** | **3 Findings (2 High, 1 Medium)** | All 6 public regex pattern entrypoints lack `with taint(#clean)`; no `@sanitizer` literal-escape helper exists; `dfa_find` has a quadratic $O(n^2)$ worst-case scan. |
| **UTF-8 Boundary Safety** | **4 Findings (1 High, 1 Medium, 2 Low)** | Regex engine matches raw bytes (splits multi-byte UTF-8 scalars); `utf8_floor_at`/`utf8_ceil_at` lack a 3-step cap on malformed continuation runs; `line_index_col_at` skews mid-codepoint offsets; `diag_sanitize_u8` treats raw UTF-8 bytes as Unicode scalars. |
| **Text / Log / Diag Injection** | **2 Findings (1 High, 1 Medium)** | `format_log_plain` and OS log/stdio sinks emit unsanitized `target`/`message`/`fields` (CWE-117 CRLF & ANSI injection); plain/ANSI diagnostic renderers do not invoke `sanitize_u8`. |
| **Perceus RC (`RC == 1`) & Memory** | **2 Findings (1 Medium, 1 Low)** | `st_add_node` breaks `RC == 1` uniqueness on `st.kinds` (`O(N^2)` COW); `log_sink_append` performs `O(max_records)` slice+push eviction. |

---

## 1. Exact `s1_v25 check` and `s1_v25 fmt --check` Results

Every `.zed` file under `libzed/src/parsing/` and `libzed/src/text/` was checked with `s1_v25 check <file>` and `s1_v25 fmt --check <file>`:

| # | File (`libzed/...`) | Lines | `s1_v25 check` | Warnings | `functions` | `structs` | `consts` | `blocks` | `insts` | `fmt --check` |
| :-: | :--- | --: | :-: | --: | --: | --: | --: | --: | --: | :-: |
| 1 | `src/parsing/regex_ast_nfa.zed` | 492 | **PASS** | 0 | 48 | 4 | 99 | 609 | 3756 | PASS |
| 2 | `src/parsing/regex_char_class.zed` | 247 | **PASS** | 0 | 21 | 0 | 40 | 181 | 1124 | PASS |
| 3 | `src/parsing/regex_dfa_match.zed` | 482 | **PASS** | 0 | 72 | 6 | 122 | 936 | 5501 | PASS |
| 4 | `src/parsing/regex_test.zed` | 126 | **PASS** | 0 | 80 | 6 | 124 | 1137 | 6224 | PASS |
| 5 | `src/parsing/tests/regex_coverage_tests.zed` | 218 | **PASS** | **4** | 79 | 6 | 122 | 1273 | 6883 | PASS |
| 6 | `src/text/diag.zed` | 403 | **PASS** | 0 | 337 | 18 | 81 | 2675 | 13386 | DRIFT |
| 7 | `src/text/diag/fix_plan.zed` | 179 | **PASS** | 0 | 9 | 0 | 0 | 220 | 897 | DRIFT |
| 8 | `src/text/diag/render.zed` | 147 | **PASS** | 0 | 297 | 11 | 67 | 2294 | 11407 | PASS |
| 9 | `src/text/log.zed` | 319 | **PASS** | 0 | 318 | 15 | 79 | 2358 | 11851 | PASS |
| 10 | `src/text/text.zed` | 287 | **PASS** | 0 | 139 | 6 | 23 | 591 | 2806 | PASS |
| 11 | `src/text/text/ascii.zed` | 226 | **PASS** | 0 | 26 | 0 | 7 | 131 | 716 | DRIFT |
| 12 | `src/text/text/utf8_slices.zed` | 346 | **PASS** | 0 | 49 | 0 | 23 | 420 | 2081 | DRIFT |
| 13 | `src/text/text_audit_test.zed` | 498 | **PASS** | 0 | 376 | 22 | 107 | 3560 | 18537 | PASS |
| **Total** | **13 files** | **3,970** | **13 PASS / 0 FAIL** | **4** | — | — | — | — | — | **9 PASS / 4 DRIFT** |

### Exact Compiler Warnings Observed (`4` total)

All 4 warnings occur in `src/parsing/tests/regex_coverage_tests.zed` (`W_UNCALLED_TEST_FN`):

1. `src/parsing/tests/regex_coverage_tests.zed:40-41`: `test_char_class_boundaries() -> bool` is marked `@test` without a `test "test_char_class_boundaries" { ... }` wrapper.
2. `src/parsing/tests/regex_coverage_tests.zed:94-95`: `test_ast_nfa_errors_and_repeats() -> bool` is marked `@test` without a `test "..." { ... }` wrapper.
3. `src/parsing/tests/regex_coverage_tests.zed:129-130`: `test_dfa_limits_and_fallback() -> bool` is marked `@test` without a `test "..." { ... }` wrapper.
4. `src/parsing/tests/regex_coverage_tests.zed:175-176`: `test_dfa_edge_and_eps_cycle() -> bool` is marked `@test` without a `test "..." { ... }` wrapper.

---

## 2. Regex Pattern Taint Sinks & Algorithmic Complexity (`src/parsing/`)

### F-01 [HIGH / Taint Sink]: Public regex pattern compilation & matching APIs omit `with taint(#clean)`

- **Locations:**
  - `src/parsing/regex_ast_nfa.zed:329` — `regex_parse_ast(pattern: Utf8String)`
  - `src/parsing/regex_ast_nfa.zed:471` — `regex_compile_nfa(pattern: Utf8String)`
  - `src/parsing/regex_dfa_match.zed:297` — `regex_compile_dfa(pattern: Utf8String)`
  - `src/parsing/regex_dfa_match.zed:449` — `regex_is_match_full(pattern: Utf8String, text: Utf8String)`
  - `src/parsing/regex_dfa_match.zed:461` — `regex_is_match(pattern: Utf8String, text: Utf8String)`
  - `src/parsing/regex_dfa_match.zed:475` — `regex_find(pattern: Utf8String, text: Utf8String)`
- **Analysis:** Under Zed's compile-time taint noninterference model (`docs/v091_features/LANGUAGE_AND_SYNTAX_V091.md` §4.4; `docs/v091_features/NET_PERSISTENCE_AND_ZEDQLITE.md` §3.4), regex pattern compilers are code-interpreting sinks and must require `pattern: Utf8String with taint(#clean)` while keeping `text: Utf8String` unrestricted for untrusted haystack data. Today, all 6 entrypoints accept unannotated `Utf8String`, allowing `taint(#user)` / `taint(#untrusted)` values to reach the regex parser and compiler without static rejection.
- **Missing Companion `@sanitizer`:** Neither `src/parsing/regex_char_class.zed` nor `src/parsing/regex_ast_nfa.zed` provides an auditable `@sanitizer` literal-quoting helper (e.g., `regex_escape(s: Utf8String with taint(#user)) -> Utf8String with taint(#clean)` escaping `\`, `.`, `*`, `+`, `?`, `(`, `)`, `[`, `]`, `{`, `}`, `|`, `^`) for safely embedding untrusted user input as a literal subpattern.
- **Verified Defense-in-Depth:** Budget caps are enforced fail-closed in `RX_CFG` (`src/parsing/regex_ast_nfa.zed:25-35`: `#max_pat_len = 4096`, `#max_depth = 64`, `#max_repeat = 64`, `#max_states = 1024`, `#max_classes = 128`) and `DFA_CFG` (`src/parsing/regex_dfa_match.zed:18-28`: `#max_dfa_states = 512`, `#ht_cap = 1024`), preventing unbounded compile-time memory exhaustion and catastrophic backtracking during `dfa_is_match` / `dfa_is_match_full` / `nfa_is_match` / `nfa_is_match_full`.

### F-02 [HIGH / Algorithmic DoS]: Quadratic $O(n^2)$ worst-case scan in `dfa_find` and `regex_find`

- **Locations:**
  - `src/parsing/regex_dfa_match.zed:360-387` (`dfa_find`)
  - `src/parsing/regex_dfa_match.zed:475-482` (`regex_find`)
- **Analysis:** Although `regex_dfa_match.zed:3` advertises linear-time `O(n)` matching, `dfa_find` only runs `dfa_is_match` (`O(n)`) as a boolean pre-check (`line 361`), and then executes a nested loop: outer `start = 0..=n` (`lines 364-367`) and inner `j = 0..n-start` stepping `dfa.full_trans` from state `0` (`lines 368-379`).
- **Trigger:** For pattern `a+b` against haystack `"a"^k ++ "x" ++ "a"^k ++ "b"` (`n = 2k + 2`), `dfa_is_match` returns `true` (because of the trailing `"a"^k ++ "b"`), and `dfa_find` performs $k + (k - 1) + \dots + 1 = \Theta(n^2)$ DFA transitions before locating the leftmost match at `start = k + 1`.
- **Remediation:** Replace the nested scan with the standard two-pass linear `O(n)` algorithm: one forward pass with `search_trans` to find the match end offset, followed by one reverse-DFA pass from that end offset to locate the leftmost start.

### F-03 [MEDIUM / Fallback Asymmetry]: `regex_find` returns `#tooComplex` on `#dfaStateLimit` without NFA fallback

- **Location:** `src/parsing/regex_dfa_match.zed:475-482` (specifically `line 479`)
- **Analysis:** `regex_is_match` and `regex_is_match_full` (`regex_dfa_match.zed:428-439`, `line 435`) gracefully fall back to lockstep Thompson NFA simulation when `compile_dfa_from_nfa` returns `#dfaStateLimit`. By contrast, `regex_find` (`line 479`) maps `#dfaStateLimit -> #tooComplex`. Patterns such as `[ab]*a[ab]{9}` (tested in `regex_coverage_tests.zed:133-137`) succeed in `regex_is_match` but fail in `regex_find`.

---

## 3. UTF-8 Boundary Safety (`src/parsing/` & `src/text/`)

### F-04 [HIGH / UTF-8 Boundary Safety]: Regex engine matches raw bytes and emits mid-codepoint byte spans

- **Locations:**
  - `src/parsing/regex_dfa_match.zed:56-63` (`nfa_state_matches_byte`, `.` wildcard at `lines 58-59`)
  - `src/parsing/regex_dfa_match.zed:364-385` (`dfa_find` byte-by-byte `start` loop)
  - `src/parsing/regex_char_class.zed:110-114` (`cls_invert` over all 256 bytes `0..=255`)
  - `src/parsing/regex_char_class.zed:163-178` (`cls_shorthand` for `\D`, `\W`, `\S`)
  - `src/parsing/regex_char_class.zed:187-195` (`parse_class_item`)
  - `src/parsing/regex_ast_nfa.zed:136-183` (`parse_char_class`)
- **Analysis:** The entire regex engine operates over single raw bytes via `s.byte_at(i)` with no UTF-8 scalar decoding or boundary awareness:
  1. **Wildcard `.` splits codepoints:** `nfa_state_matches_byte` (`regex_dfa_match.zed:58-59`) accepts any single byte `b != 10`. Matching `.` against `"é"` (`[0xC3, 0xA9]`) via `regex_find(".", "é")` returns `(0, 1)` — a mid-codepoint byte span.
  2. **Negated classes & shorthands (`[^...]`, `\D`, `\W`, `\S`):** `cls_invert` (`regex_char_class.zed:110-114`) flips all 256 bits (`0..=255`), so negated classes match individual UTF-8 lead (`0xC2..=0xF4`) and continuation (`0x80..=0xBF`) bytes independently and return mid-codepoint spans.
  3. **Multi-byte literals inside `[...]`:** `parse_class_item` (`regex_char_class.zed:187-195`) reads one raw byte at a time, silently decomposing `[é]` into the 2-byte set `{0xC3, 0xA9}`. Consequently, `[é]` falsely matches `"à"` (`[0xC3, 0xA0]`) at span `(0, 1)`.
  4. **Unaligned `dfa_find` start positions:** `dfa_find` (`regex_dfa_match.zed:364`) tests every byte index `start = 0..=n` without skipping UTF-8 continuation bytes, allowing matches to start or terminate inside multi-byte scalars.
- **Remediation:** Either compile `.` / negated classes to RFC 3629 UTF-8 byte-automaton sequences (matching valid 1..4-byte UTF-8 sequences as atomic units) and reject or decode multi-byte scalars inside `[...]`, or explicitly document and type the API as byte-oriented (`Bytes`) rather than `Utf8String`.

### F-05 [MEDIUM / UTF-8 Boundary Safety]: `utf8_floor_at` and `utf8_ceil_at` are unbounded (`O(N)`) on malformed continuation runs and do not verify lead validity

- **Locations:**
  - `src/text/text/utf8_slices.zed:281-301` (`utf8_floor_at`, `utf8_ceil_at`)
  - `src/text/text.zed:168-172` (public re-exports `utf8_floor_boundary`, `utf8_ceil_boundary`)
- **Analysis:**
  - Both docstrings guarantee "`O(1)`, at most 3 steps", but neither loop (`utf8_slices.zed:285-289`, `296-300`) enforces a 3-step limit. On an unvalidated `[int]` slice containing `N` consecutive continuation bytes (`0x80..=0xBF`), both functions scan in `O(N)`.
  - If `bs[0]` is a continuation byte (e.g., `[0x80, 0x80]`), `utf8_floor_at(bs, 1)` returns `0`, which is still a continuation byte rather than a valid UTF-8 character boundary.
  - Because the loop only tests `utf8_check_cont`, invalid lead bytes (`0xC0`, `0xC1`, `0xF5..=0xFF`) or truncated multi-byte sequences are silently accepted as boundaries.
- **Verified Positive Control:** `utf8_validate_slice` (`utf8_slices.zed:203-219`) and `utf8_validate_bytes` (`utf8_slices.zed:249-263`) accurately implement strict RFC 3629 validation: rejecting overlongs (`0xC0..=0xC1`, `0xE0 0x80..0x9F`, `0xF0 0x80..0x8F`), UTF-16 surrogates (`0xED 0xA0..0xBF`), scalars `> U+10FFFF` (`0xF4 0x90..0xBF`, `0xF5..0xFF`), stray continuation bytes, and truncated trailing sequences.

### F-06 [LOW / UTF-8 Boundary Safety]: `line_index_col_at` skews column numbers for mid-codepoint byte offsets

- **Location:** `src/text/text.zed:252-258` (`line_index_col_at`), calling `utf8_scalar_count_range` (`src/text/text/utf8_slices.zed:304-318`)
- **Analysis:** On a line beginning with `"é"` (`[0xC3, 0xA9]` at bytes `0..2`), passing a mid-codepoint `offset = 1` counts the non-continuation lead byte `0xC3` in `[0, 1)`, returning `col = 2` (identical to `offset = 2`, the following character) instead of `col = 1`. Flooring `clamped` with `utf8_floor_at(bs, clamped)` before calling `utf8_scalar_count_range` fixes mid-codepoint column attribution.

### F-07 [LOW / UTF-8 Sanitization Semantics]: `diag_sanitize_u8` interprets `[int]` input as Unicode codepoints rather than UTF-8 bytes

- **Locations:**
  - `src/text/diag/render.zed:37-60` (`sanitize_scalar`, `diag_sanitize_u8`)
  - `src/text/diag.zed:151-156` (public re-export `sanitize_u8`)
- **Analysis:** Despite the `_u8` suffix and `[int]` parameter type matching `SourceFile.content: [int]` (raw UTF-8 bytes), `sanitize_scalar` (`render.zed:37`) checks the Unicode scalar range `int[0..=55295, 57344..=1114111]` and formats any value `>= 127` as `\u{XXXX}` (`lines 43-45`). Passing raw UTF-8 bytes of `"é"` (`[0xC3, 0xA9]`) emits `"\u{00c3}\u{00a9}"` (two Latin-1 codepoints) instead of `"\u{00e9}"` (or preserving valid printable UTF-8), and a UTF-8-encoded bidi override (`U+202E` = `[0xE2, 0x80, 0xAE]`) is escaped as three byte-level codepoints rather than decoded as `U+202E`. Additionally, the docstrings at `diag.zed:151-152` and `render.zed:48-49` mention "prelude `text_escape_needed`", which is never called.

---

## 4. Text, Logging & Diagnostic Injection Findings (`src/text/`)

### F-08 [HIGH / Log & Terminal Injection (CWE-117)]: `format_log_plain` and OS log/stdio sinks emit unsanitized strings

- **Locations:**
  - `src/text/log.zed:169-192` (`format_log_plain`)
  - `src/text/log.zed:270-289` (`os_log_write_line`, `os_log_write_plain`, `os_log_write_batch`)
  - `src/text/log.zed:292-319` (`os_log_stdout_line`, `os_log_stderr_line`, `os_log_stdout_plain`, `os_log_stderr_plain`)
- **Analysis:** While `format_log_json` (`log.zed:195-213`) escapes `target`, `message`, `f.key`, and `f.val` via `json_escape_str` (verified non-double-escaping against `src/codec/base.zed:304-342`), `format_log_plain` (`log.zed:170-191`) concatenates `rec.target`, `rec.message`, `f.key`, and `f.val` verbatim. Any untrusted value containing `\n`, `\r`, or ANSI/VT100 escape sequences (`\u{1b}[...`) can forge fake log entries or hijack terminal state when written via `os_log_write_plain`, `os_log_write_batch(..., false)`, `os_log_stdout_plain`, or `os_log_stderr_plain`. None of the OS sink entrypoints enforce `with taint(#clean)` or strip/escape control and bidi characters.

### F-09 [MEDIUM / Terminal Escape & Bidi Injection]: Diagnostic plain/ANSI renderers omit control/bidi sanitization

- **Locations:**
  - `src/text/diag.zed:286-342` (`render_doc_body_lines`, `render_doc_text`, `render_diag_plain`, `render_diag_ansi`)
  - `src/text/diag/render.zed:65-89` (`diag_span_location_str`, `diag_format_header`)
- **Analysis:** `src/text/diag.zed` exports `sanitize_u8` for control-character and bidi sanitization, yet `render_diag_plain`, `render_diag_ansi`, and `render_bag_plain` interpolate `doc.code`, `doc.title`, `sf.name`, `lb.message`, `nt`, and `rp.title` directly without sanitizing `\u{1b}` (ANSI escapes), C0/C1 controls, or Trojan Source bidi overrides (`U+202A..U+202E`, `U+2066..U+2069`). By contrast, `diag_write_fields_json` (`diag/render.zed:107-147`) properly escapes all string fields via `json_escape_str`.

---

## 5. Perceus Reference-Counting (`RC == 1`) & Memory Findings

### F-10 [MEDIUM / Perceus RC Uniqueness]: `st_add_node` forces `O(N^2)` COW copies of `ParseSt.kinds`

- **Location:** `src/parsing/regex_ast_nfa.zed:117-120`
- **Code:**
  ```zed
  local st_add_node(st: ParseSt, k: int, a0: int, a1: int, v: int) -> (ParseSt, int) = (
      st with { kinds = st.kinds.push(k), a0 = st.a0.push(a0), a1 = st.a1.push(a1), val = st.val.push(v) },
      st.kinds.len,
  );
  ```
- **Analysis:** Evaluating `st.kinds.len` in the second element of the return tuple keeps `st` / `st.kinds` alive across `st.kinds.push(k)`, elevating its reference count (`RC >= 2`) and preventing Perceus in-place array reuse. Every AST node insertion therefore triggers a full COW copy of `kinds` (`O(N^2)` total across a `4096`-byte pattern). Compare with `nfa_add` (`regex_ast_nfa.zed:363-370`) and `source_map_add` (`text.zed:274-276`), which bind `id = ns.kinds.len;` / `fid = file_idx(sm.files.len);` **before** `.push(...)` to preserve `RC == 1`.

### F-11 [LOW / Allocation & Eviction Complexity]: `log_sink_append` copies `O(max_records)` on every full-buffer append

- **Location:** `src/text/log.zed:127-129` (`sink.records.slice(1, sink.records.len).push(rec)`)
- **Analysis:** Although `LogSink` is documented as a "Bounded deterministic log ring buffer" (`log.zed:86`), once `sink.records.len >= sink.max_records`, each `log_emit` / `os_log_stamp_record` allocates a new sliced array of length `max_records - 1` and pushes `rec`, making steady-state logging `O(max_records)` per event rather than `O(1)`.
- **Additional Minor RC Note:** `src/parsing/regex_ast_nfa.zed:331-342` binds a single empty array `e: [int] = []` across all 5 `ParseSt` fields (`kinds`, `a0`, `a1`, `val`, `class_words`); this causes a one-time COW on the first push to each field (benign, `O(1)`).
- **Verified RC-Clean Hotspots:** `nfa_add` (`regex_ast_nfa.zed:361-371`), `compile_single_dfa` / `dfa_intern` (`regex_dfa_match.zed:172-267`), `diag_radix_pass` / `diag_sweep_conflicts` (`diag/fix_plan.zed:57-179`), and `source_map_add` (`text.zed:273-277`) all preserve linear `RC == 1` ownership across in-place `.set(...)` / `.push(...)` updates.

---

## 6. Prioritized Remediation Checklist

1. **[P0 — Taint Sinks]** Annotate `pattern: Utf8String with taint(#clean)` on `regex_parse_ast`, `regex_compile_nfa`, `regex_compile_dfa`, `regex_is_match_full`, `regex_is_match`, and `regex_find`, and add an auditable `@sanitizer` `regex_escape` helper in `src/parsing/`.
2. **[P0 — DoS]** Replace `dfa_find`'s nested $O(n^2)$ loop (`src/parsing/regex_dfa_match.zed:364-385`) with a two-pass forward+reverse DFA `O(n)` span finder (and optionally add Thompson NFA span fallback on `#dfaStateLimit` at `line 479`).
3. **[P0 — CWE-117]** Sanitize control characters (`\r`, `\n`, `\u{1b}`, C0/C1) and bidi overrides in `format_log_plain` (`src/text/log.zed:169-192`) and in plain/ANSI diagnostic renderers (`src/text/diag.zed:286-342`, `src/text/diag/render.zed:65-89`).
4. **[P1 — UTF-8 Safety]** Align `src/parsing/` with UTF-8 scalar boundaries (UTF-8 byte-automata for `.` / `[^...]` / `\D`/`\W`/`\S`, multi-byte decoding in `[...]`, char-boundary `start` advancement in `dfa_find`), cap `utf8_floor_at`/`utf8_ceil_at` at 3 steps with lead-byte checks (`src/text/text/utf8_slices.zed:281-301`), floor `clamped` in `line_index_col_at` (`src/text/text.zed:255`), and decode UTF-8 scalars in `diag_sanitize_u8` (`src/text/diag/render.zed:50-60`).
5. **[P1 — RC & Hygiene]** Bind `id = st.kinds.len;` before `st with { ... }` in `st_add_node` (`src/parsing/regex_ast_nfa.zed:117-120`), wrap the 4 `@test` functions in `src/parsing/tests/regex_coverage_tests.zed` in `test "..." { ... }` blocks to clear all 4 `W_UNCALLED_TEST_FN` warnings, and run `s1_v25 fmt` on the 4 drifted `src/text/` files.
