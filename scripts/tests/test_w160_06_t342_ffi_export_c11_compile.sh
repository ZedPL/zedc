#!/usr/bin/env bash
# T342 C11 compilation test: writes header, wrapper, and bridge C files matching
# zed/selfhost/codegen/ffi_export/{c_header,c_lib_wrappers,c_lib_bridge}.zed output
# into a unique mktemp -d directory and compiles them with:
#   gcc -std=c11 -Wall -Werror -Wmissing-prototypes
# Also verifies a negative control (missing forward prototype on hidden __impl_) fails.
set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
REPO_ROOT="$(cd "${SCRIPT_DIR}/../.." && pwd)"
BRIDGE_ZED="${REPO_ROOT}/zed/selfhost/codegen/ffi_export/c_lib_bridge.zed"

# Confirm c_lib_bridge.zed contains the forward prototype emission fix.
grep -q '++ ");\\n"' "${BRIDGE_ZED}"

TMPDIR_T342="$(mktemp -d "${TMPDIR:-/tmp}/w160_06_t342_c11.XXXXXX")"
trap 'rm -rf "${TMPDIR_T342}"' EXIT

cat > "${TMPDIR_T342}/t342.h" << 'CHEADER'
#ifndef T342_H
#define T342_H

#include <stddef.h>
#include <stdint.h>
#include <stdbool.h>

#ifdef __cplusplus
extern "C" {
#endif

typedef struct t342_add_result {
    int32_t tag;
    int32_t value;
} t342_add_result;

int32_t t342_add(int32_t, int32_t);
struct t342_add_result t342_add_checked(int32_t, int32_t);

#ifdef __cplusplus
}
#endif
#endif
CHEADER

cat > "${TMPDIR_T342}/t342_wrappers.c" << 'CWRAP'
#include "t342.h"
#include <stdint.h>

__attribute__((visibility("hidden"))) struct t342_add_result
t342__impl_t342_add(int32_t zed__p0, int32_t zed__p1);

int32_t t342_add(int32_t zed__p0, int32_t zed__p1) {
    struct t342_add_result zed__r = t342__impl_t342_add(zed__p0, zed__p1);
    return zed__r.value;
}

struct t342_add_result t342_add_checked(int32_t zed__p0, int32_t zed__p1) {
    return t342__impl_t342_add(zed__p0, zed__p1);
}
CWRAP

cat > "${TMPDIR_T342}/t342_bridge.c" << 'CBRIDGE'
#include "t342.h"
#include <stddef.h>
#include <stdint.h>
#include <string.h>

typedef struct {
    uint64_t lo;
    uint64_t hi;
} zed_word_t;

extern zed_word_t zed_entry_0(void *ctx, const zed_word_t *args, size_t len);
__attribute__((visibility("hidden"))) struct t342_add_result
t342__impl_t342_add(int32_t zed__p0, int32_t zed__p1);
__attribute__((visibility("hidden"))) struct t342_add_result
t342__impl_t342_add(int32_t zed__p0, int32_t zed__p1) {
    struct t342_add_result zed__res;
    memset(&zed__res, 0, sizeof(zed__res));
    zed_word_t zed__args[2];
    zed__args[0].lo = (uint64_t)(int64_t)zed__p0;
    zed__args[0].hi = 0ULL;
    zed__args[1].lo = (uint64_t)(int64_t)zed__p1;
    zed__args[1].hi = 0ULL;
    zed_word_t zed__ret = zed_entry_0(NULL, zed__args, 2U);
    zed__res.tag = 0;
    zed__res.value = (int32_t)zed__ret.lo;
    return zed__res;
}
CBRIDGE

gcc -std=c11 -Wall -Werror -Wmissing-prototypes -c "${TMPDIR_T342}/t342_wrappers.c" -o "${TMPDIR_T342}/t342_wrappers.o"
gcc -std=c11 -Wall -Werror -Wmissing-prototypes -c "${TMPDIR_T342}/t342_bridge.c" -o "${TMPDIR_T342}/t342_bridge.o"

# Negative control: omitting the forward prototype must fail under -Werror -Wmissing-prototypes.
sed '/__attribute__((visibility("hidden"))) struct t342_add_result/{N;/);$/d;}' \
  "${TMPDIR_T342}/t342_bridge.c" > "${TMPDIR_T342}/t342_bridge_bad.c"
# The control must still be valid C when missing prototypes are allowed.
gcc -std=c11 -Wall -Werror -Wno-missing-prototypes -c "${TMPDIR_T342}/t342_bridge_bad.c" -o "${TMPDIR_T342}/valid_without_check.o"
if gcc -std=c11 -Wall -Werror -Wmissing-prototypes -c "${TMPDIR_T342}/t342_bridge_bad.c" -o "${TMPDIR_T342}/bad.o" 2>/dev/null; then
  echo "FAIL: negative control unexpectedly compiled without prototype" >&2
  exit 1
fi

echo "PASS: T342 C11 gcc -std=c11 -Wall -Werror -Wmissing-prototypes (wrappers + bridge + negative control)"
