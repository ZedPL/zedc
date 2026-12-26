#!/usr/bin/env bash
# Standalone shell verification suite for packaging/mise-asdf/bin/list-all (CODEX_AUDIT R6 P2)
# Uses a local stub curl fixture (zero external network access) to test:
#   1. Multi-page GitHub Link rel="next" pagination + JSON parsing (nested objects, drafts, dedup, SemVer sort)
#   2. Strict POSIX fallback JSON parser (PATH without python3, jq, or node)
#   3. Empty valid JSON array response ([]) -> exit 0, empty stdout
#   4. Fail-closed behavior on curl failure, HTTP 500, HTTP 304, non-array JSON, malformed JSON,
#      empty body, HTTPS->HTTP downgrade, and MAX_PAGES overflow
set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
LIST_ALL="${SCRIPT_DIR}/bin/list-all"

if [ ! -x "$LIST_ALL" ]; then
  echo "FAIL: ${LIST_ALL} is missing or not executable" >&2
  exit 1
fi

TMP_ROOT="$(mktemp -d)"
trap 'exit 129' HUP
trap 'exit 130' INT
trap 'exit 143' TERM
trap 'rm -rf "$TMP_ROOT"' EXIT

STUB_BIN="${TMP_ROOT}/stub_bin"
POSIX_BIN="${TMP_ROOT}/posix_bin"
JQ_BIN="${TMP_ROOT}/jq_bin"
mkdir -p "$STUB_BIN" "$POSIX_BIN" "$JQ_BIN"

# Build minimal PATH directories to exercise jq and strict POSIX fallback independently
for cmd in sh awk sed sort mktemp rm cat printf tr; do
  cmd_path="$(command -v "$cmd" || true)"
  if [ -n "$cmd_path" ]; then
    ln -sf "$cmd_path" "${POSIX_BIN}/${cmd}"
    ln -sf "$cmd_path" "${JQ_BIN}/${cmd}"
  fi
done
if command -v jq >/dev/null 2>&1; then
  ln -sf "$(command -v jq)" "${JQ_BIN}/jq"
fi

# Create local stub curl controlled by STUB_MODE
cat > "${STUB_BIN}/curl" <<'EOF'
#!/usr/bin/env sh
set -eu

hdr=""
out=""
url=""
while [ $# -gt 0 ]; do
  case "$1" in
    -D) hdr="$2"; shift 2 ;;
    -o) out="$2"; shift 2 ;;
    -H|--proto|--retry) shift 2 ;;
    -*) shift ;;
    *) url="$1"; shift ;;
  esac
done

case "${STUB_MODE:-}" in
  multipage)
    case "$url" in
      *"cursor=p2"*)
        printf 'HTTP/1.1 200 OK\r\nlink: <https://api.github.com/repos/ZedPL/zedc/releases?cursor=p1>; rel="prev", <https://api.github.com/repos/ZedPL/zedc/releases?cursor=p3>; title="a, b"; rel="next"\r\n\r\n' > "$hdr"
        cat > "$out" <<'JSON'
[
  {"tag_name": "v0.9.1", "draft": false, "body": "notes mentioning \"tag_name\":\"v9.9.9\""},
  {"tag_name": "not-a-v-tag", "draft": false},
  {"tag_name": "v0.9.1-rc1", "draft": false}
]
JSON
        ;;
      *"cursor=p3"*)
        printf 'HTTP/1.1 200 OK\r\nLink: <https://api.github.com/repos/ZedPL/zedc/releases?cursor=p2>; rel="prev", <https://api.github.com/repos/ZedPL/zedc/releases>; rel="first"\r\n\r\n' > "$hdr"
        cat > "$out" <<'JSON'
[
  {"tag_name": "v0.8.0", "draft": false},
  {"tag_name": "v0.9.0", "draft": false},
  {"tag_name": "v0.9.1", "draft": false}
]
JSON
        ;;
      *)
        printf 'HTTP/1.1 200 OK\r\nLink: <https://api.github.com/repos/ZedPL/zedc/releases?cursor=p2>; rel="next", <https://api.github.com/repos/ZedPL/zedc/releases?cursor=p3>; rel="last"\r\n\r\n' > "$hdr"
        cat > "$out" <<'JSON'
[
  {
    "tag_name": "v0.10.0",
    "draft": false,
    "assets": [{"name": "zed.tar.gz", "tag_name": "v99.0.0", "draft": true}],
    "author": {"login": "zedbot", "tag_name": "v88.0.0"}
  },
  {"tag_name": "v0.9.2-draft", "draft": true},
  {"tag_name": "v0.10.0-rc1", "draft": false}
]
JSON
        ;;
    esac
    ;;
  empty_valid)
    printf 'HTTP/1.1 200 OK\r\nContent-Type: application/json\r\n\r\n' > "$hdr"
    printf '[]\n' > "$out"
    ;;
  curl_fail)
    printf 'curl: (22) The requested URL returned error: 500\n' >&2
    exit 22
    ;;
  http_500_zero_rc)
    printf 'HTTP/1.1 500 Internal Server Error\r\nContent-Type: application/json\r\n\r\n' > "$hdr"
    printf '{"message":"Internal Server Error"}\n' > "$out"
    exit 0
    ;;
  http_304)
    printf 'HTTP/1.1 304 Not Modified\r\n\r\n' > "$hdr"
    printf '[]\n' > "$out"
    exit 0
    ;;
  non_array)
    printf 'HTTP/1.1 200 OK\r\nContent-Type: application/json\r\n\r\n' > "$hdr"
    printf '{"message":"API rate limit exceeded"}\n' > "$out"
    ;;
  malformed_json)
    printf 'HTTP/1.1 200 OK\r\nContent-Type: application/json\r\n\r\n' > "$hdr"
    printf '[{"tag_name":"v0.9.0"\n' > "$out"
    ;;
  empty_body)
    printf 'HTTP/1.1 200 OK\r\nContent-Type: application/json\r\n\r\n' > "$hdr"
    : > "$out"
    ;;
  downgrade)
    printf 'HTTP/1.1 200 OK\r\nLink: <http://insecure.example/releases?page=2>; rel="next"\r\n\r\n' > "$hdr"
    printf '[{"tag_name":"v0.9.1","draft":false}]\n' > "$out"
    ;;
  infinite_pages)
    printf 'HTTP/1.1 200 OK\r\nLink: <https://api.github.com/repos/ZedPL/zedc/releases?cursor=more>; rel="next"\r\n\r\n' > "$hdr"
    printf '[{"tag_name":"v0.9.0","draft":false}]\n' > "$out"
    ;;
  *)
    printf 'unknown STUB_MODE: %s\n' "${STUB_MODE:-}" >&2
    exit 99
    ;;
esac
EOF
chmod +x "${STUB_BIN}/curl"
ln -sf "${STUB_BIN}/curl" "${POSIX_BIN}/curl"
ln -sf "${STUB_BIN}/curl" "${JQ_BIN}/curl"

fail() {
  echo "FAIL: $*" >&2
  exit 1
}

assert_eq() {
  local expected="$1"
  local actual="$2"
  local msg="$3"
  if [ "$expected" != "$actual" ]; then
    echo "FAIL: ${msg}" >&2
    echo "  expected: $(printf '%q' "$expected")" >&2
    echo "  actual:   $(printf '%q' "$actual")" >&2
    exit 1
  fi
}

run_expect_ok() {
  local label="$1"
  local mode="$2"
  local expected="$3"
  local use_path="$4"
  local out_file="${TMP_ROOT}/out.txt"
  local err_file="${TMP_ROOT}/err.txt"
  local rc=0
  PATH="$use_path" STUB_MODE="$mode" ZED_RELEASES_CURL_RETRIES=0 "$LIST_ALL" >"$out_file" 2>"$err_file" || rc=$?
  if [ "$rc" -ne 0 ]; then
    fail "${label}: expected exit 0, got rc=${rc}, stderr=$(cat "$err_file")"
  fi
  local actual
  actual="$(cat "$out_file")"
  assert_eq "$expected" "$actual" "${label}: stdout mismatch"
  echo "PASS: ${label}"
}

run_expect_fail() {
  local label="$1"
  local mode="$2"
  local use_path="$3"
  local extra_max_pages="${4:-50}"
  local out_file="${TMP_ROOT}/out.txt"
  local err_file="${TMP_ROOT}/err.txt"
  local rc=0
  PATH="$use_path" STUB_MODE="$mode" ZED_RELEASES_CURL_RETRIES=0 ZED_RELEASES_MAX_PAGES="$extra_max_pages" \
    "$LIST_ALL" >"$out_file" 2>"$err_file" || rc=$?
  if [ "$rc" -eq 0 ]; then
    fail "${label}: expected non-zero exit code, got rc=0, stdout=$(cat "$out_file")"
  fi
  local actual
  actual="$(cat "$out_file")"
  assert_eq "" "$actual" "${label}: failed run must emit empty stdout"
  if [ ! -s "$err_file" ]; then
    fail "${label}: failed run must write diagnostic to stderr"
  fi
  echo "PASS: ${label} (rc=${rc})"
}

DEFAULT_PATH="${STUB_BIN}:${PATH}"
EXPECTED_MULTI=$'0.8.0\n0.9.0\n0.9.1-rc1\n0.9.1\n0.10.0-rc1\n0.10.0'

# 1. Multi-page GitHub Link pagination (python3/default, jq, and strict POSIX fallback)
run_expect_ok "1a. multi-page Link pagination (default/python3 parser)" "multipage" "$EXPECTED_MULTI" "$DEFAULT_PATH"
if [ -x "${JQ_BIN}/jq" ]; then
  run_expect_ok "1b. multi-page Link pagination (jq parser)" "multipage" "$EXPECTED_MULTI" "$JQ_BIN"
fi
run_expect_ok "1c. multi-page Link pagination (strict POSIX fallback)" "multipage" "$EXPECTED_MULTI" "$POSIX_BIN"

# 2. Empty valid response ([]) -> exit 0, empty stdout
run_expect_ok "2a. empty valid JSON array (default parser)" "empty_valid" "" "$DEFAULT_PATH"
run_expect_ok "2b. empty valid JSON array (strict POSIX fallback)" "empty_valid" "" "$POSIX_BIN"

# 3. Fail-closed on curl failure, HTTP 500, non-2xx, malformed/non-array JSON, downgrade, MAX_PAGES
run_expect_fail "3a. failing curl / HTTP 500 (rc=22)" "curl_fail" "$DEFAULT_PATH"
run_expect_fail "3b. HTTP 500 header even with curl rc=0" "http_500_zero_rc" "$DEFAULT_PATH"
run_expect_fail "3c. non-2xx HTTP 304 status" "http_304" "$DEFAULT_PATH"
run_expect_fail "3d. non-array JSON rate-limit object (default parser)" "non_array" "$DEFAULT_PATH"
run_expect_fail "3e. non-array JSON rate-limit object (strict POSIX fallback)" "non_array" "$POSIX_BIN"
run_expect_fail "3f. malformed truncated JSON (default parser)" "malformed_json" "$DEFAULT_PATH"
run_expect_fail "3g. malformed truncated JSON (strict POSIX fallback)" "malformed_json" "$POSIX_BIN"
run_expect_fail "3h. empty response body" "empty_body" "$DEFAULT_PATH"
run_expect_fail "3i. HTTPS->HTTP downgrade in Link rel=next" "downgrade" "$DEFAULT_PATH"
run_expect_fail "3j. MAX_PAGES pagination limit overflow" "infinite_pages" "$DEFAULT_PATH" 2

echo "ALL_TEST_LIST_ALL_SH_PASSED"
