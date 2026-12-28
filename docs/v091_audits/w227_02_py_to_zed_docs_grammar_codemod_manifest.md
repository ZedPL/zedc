# Wave 227-02 Mapping Manifest: Pure-Zed Docs, Grammar Codemod, and CLI Sync Tooling

**Shard:** `w227_02_py_to_zed_docs_grammar_codemod`
**Scope:** Rewrite all 10 assigned Python scripts (grammar codemod, evergreen docs/examples verifier, CLI-reference sync checker, grammar readiness verifier, and all 6 test suites) into 100% pure Zed (`.zed`) under `zed/selfhost/tooling/py_migrated/docs_grammar/`.
**Cutover Status:** Parallel shard deliverable only. Legacy `.py` files and `.github/workflows/*` remain untouched until the atomic final cutover commit.

## 1. Original Python to Pure-Zed Replacement Mapping

| # | Original Python Script | Pure-Zed Replacement Module(s) | CLI / Entrypoint Invocation |
|---|---|---|---|
| 1 | `scripts/check_cli_reference_sync.py` | `zed/selfhost/tooling/py_migrated/docs_grammar/cli_ref_sync.zed` (`PortCaps = []`), `cli_ref_sync_cli.zed` | `zedc run zed/selfhost/tooling/py_migrated/docs_grammar/cli_ref_sync_cli.zed -- [--repo-root <path>]` |
| 2 | `scripts/codemod_v091_grammar.py` | `codemod_types.zed` (`PortCaps = []`), `codemod_lex.zed` (`PortCaps = []`), `codemod_helpers.zed` (`PortCaps = []`), `codemod_transform.zed` (`PortCaps = []`), `codemod_cli.zed` | `zedc run zed/selfhost/tooling/py_migrated/docs_grammar/codemod_cli.zed -- [--check \| --write] [--root <dir>] [--include-docs] [--json] [--max-files N] [paths...]` |
| 3 | `scripts/verify_evergreen_docs_and_examples.py` | `evergreen_checks.zed` (`PortCaps = []`), `evergreen_highlight.zed` (`PortCaps = []`), `evergreen_syntax.zed` (`PortCaps = []`), `evergreen_docs_cli.zed` | `zedc run zed/selfhost/tooling/py_migrated/docs_grammar/evergreen_docs_cli.zed -- [--repo-root <path>] [--skip-compile] [--self-test] [--json]` |
| 4 | `scripts/verify_v091_grammar_readiness.py` | `grammar_sync_checks.zed` (`PortCaps = []`), `grammar_readiness_cli.zed` | `zedc run zed/selfhost/tooling/py_migrated/docs_grammar/grammar_readiness_cli.zed -- [--repo-root <path>] [--json] [--codemod-sample N]` |
| 5 | `scripts/test_61t_codemod_v091_grammar.py` | `test_codemod_edge_and_61t.zed` (`PortCaps = []`), `run_all_tests.zed` (`PortCaps = []`) | `zedc run zed/selfhost/tooling/py_migrated/docs_grammar/run_all_tests.zed` |
| 6 | `scripts/test_w192_70_docs_cli_wiki_check.py` | `test_docs_evergreen_and_sync.zed` (`PortCaps = []`), `run_all_tests.zed` (`PortCaps = []`) | `zedc run zed/selfhost/tooling/py_migrated/docs_grammar/run_all_tests.zed` |
| 7 | `scripts/tests/test_agy59s_evergreen_spec_grammar_sync.py` | `test_docs_evergreen_and_sync.zed` (`PortCaps = []`), `run_all_tests.zed` (`PortCaps = []`) | `zedc run zed/selfhost/tooling/py_migrated/docs_grammar/run_all_tests.zed` |
| 8 | `scripts/tests/test_codemod_v091_grammar.py` | `test_codemod_core.zed` (`PortCaps = []`), `run_all_tests.zed` (`PortCaps = []`) | `zedc run zed/selfhost/tooling/py_migrated/docs_grammar/run_all_tests.zed` |
| 9 | `scripts/tests/test_w170_codemod_v091_edge_cases.py` | `test_codemod_edge_and_61t.zed` (`PortCaps = []`), `run_all_tests.zed` (`PortCaps = []`) | `zedc run zed/selfhost/tooling/py_migrated/docs_grammar/run_all_tests.zed` |
| 10 | `scripts/tests/test_w170_docs_evergreen_highlight.py` | `test_docs_evergreen_and_sync.zed` (`PortCaps = []`), `run_all_tests.zed` (`PortCaps = []`) | `zedc run zed/selfhost/tooling/py_migrated/docs_grammar/run_all_tests.zed` |

### Shared Pure-Zed Support Modules
- `zed/selfhost/tooling/py_migrated/docs_grammar/text_ops.zed` (`PortCaps = []`): Pure-Zed string slicing, ASCII case-folding, line splitting, search/replace, path helpers, integer formatting/parsing, and JSON escaping.
- `zed/selfhost/tooling/py_migrated/docs_grammar/io_bridge.zed`: Thin OS/FS/process boundary isolating pure-Zed `s1_*` runtime ABI calls (`s1_io_read_file`, `s1_fs_write_file_atomic`, `s1_os_path_exists`, `s1_os_getenv`, `s1_getcwd`, `s1_unlink`, `s1_system`, `s1_getpid`).

## 2. Module Inventory & Engineering Gates

All 19 `.zed` modules satisfy:
- `<= 500` lines per file (`0` violations)
- `<= 110` characters per line (`0` violations)
- `<= 80` lines per production function (`0` violations)
- `PortCaps = []` on all 14 pure logic, analysis, validator, and self-test submodules (I/O isolated strictly to `io_bridge.zed` and the 4 `*_cli.zed` entrypoints)
- `0` `.py` files added or modified
- `0` deprecated branding leaks and `0` machine-path leaks

## 3. Live Verification Log (`s1_v25 check` + `s1_v25 build`)

- `s1_v25 check`: **19/19 PASS (`rc=0`)** across every `.zed` file in `zed/selfhost/tooling/py_migrated/docs_grammar/`.
- `s1_v25 build` (`x86_64-unknown-linux-gnu`, `opt=release`): **5/5 PASS (`rc=0`)** emitting relocatable ELF64 objects for:
  - `cli_ref_sync_cli.zed` (`161,608` bytes)
  - `codemod_cli.zed` (`526,040` bytes)
  - `evergreen_docs_cli.zed` (`782,088` bytes)
  - `grammar_readiness_cli.zed` (`1,086,384` bytes)
  - `run_all_tests.zed` (`981,096` bytes)
- Pure-Zed RTG self-test suite (`run_all_tests.zed`) exercises all migrated validators, codemod transforms, edge cases, continuation guards, lexical shadowing, CommonMark fence parsing, `<pre><code>` syntax highlighting, deprecated branding checks, CLI-reference sync, and evergreen spec-grammar sync, including RED->GREEN negative controls.
