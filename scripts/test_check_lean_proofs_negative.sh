#!/usr/bin/env bash
# test_check_lean_proofs_negative.sh — Red-then-green negative & positive self-test suite
# for scripts/check_lean_proofs.sh (Audit Proofs L2 & L3).
# Delegates directly to `scripts/check_lean_proofs.sh --self-test`.
set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
exec bash "${SCRIPT_DIR}/check_lean_proofs.sh" --self-test "$@"
