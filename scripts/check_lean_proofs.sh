#!/usr/bin/env bash
# check_lean_proofs.sh — Zero-trust Lean 4 proof verification gate for ZedPL/zedc.
# Verifies ZedVerify.lean, TypedIrSoundness.lean, and PerceusVerifierSound.lean
# with `--trust=0 -DwarningAsError=true` (zero sorry, zero custom axioms, zero warnings).
set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
REPO_ROOT="$(cd "${SCRIPT_DIR}/.." && pwd)"

if ! command -v lean >/dev/null 2>&1; then
  if [ -x "${HOME}/.elan/bin/lean" ]; then
    export PATH="${HOME}/.elan/bin:${PATH}"
  else
    echo "ERROR: lean 4 binary not found in PATH or \${HOME}/.elan/bin" >&2
    exit 1
  fi
fi

echo "==> Lean toolchain: $(lean --version)"

PROOF_FILES=(
  "verify/lean/ZedVerify.lean"
  "verify/lean/TypedIrSoundness.lean"
  "verify/lean/PerceusVerifierSound.lean"
  "verify/lean/OptBlitzSound.lean"
  "verify/lean/BeyondPerceusSound.lean"
  "verify/lean/WaveO1OptSound.lean"
  "verify/lean/WaveO2OptSound.lean"
  "verify/lean/WaveO2DOptSound.lean"
  "verify/lean/WaveO4OptSound.lean"
  "verify/lean/X64AbiColdSound.lean"
  "verify/lean/SsaLoopUnrollSound.lean"
  "verify/lean/PerceusFipReuseSound.lean"
  "verify/lean/CalmBarrierSignerSound.lean"
  "verify/lean/SccpGvnSound.lean"
  "verify/lean/WithStrOptSound.lean"
  "verify/lean/X64SchedTailcallSound.lean"
  "verify/lean/IeeeSimdVectorSound.lean"
  "verify/lean/SlpArrUniqSound.lean"
  "verify/lean/PgoInlineArm64Sound.lean"
  "verify/lean/WaveO45OptSound.lean"
  "verify/lean/StoreSinkFipRegCoalSound.lean"
  "verify/lean/WaveO6OptSound.lean"
  "verify/lean/ArrElseHoistBceSound.lean"
  "verify/lean/ConstRematFuseCmpSound.lean"
  "verify/lean/DbspZsetIncrementalSound.lean"
  "verify/lean/RiscvPeepholeSound.lean"
  "verify/lean/AdHessianAtomBubbleSound.lean"
  "verify/lean/AffineWavefrontDpSound.lean"
  "verify/lean/OptPipelineComposeSound.lean"
  "verify/lean/IfConvertImmRematSound.lean"
  "verify/lean/ParseNumDomainSound.lean"
  "verify/lean/PerceusZeroAliasMemorySound.lean"
  "verify/lean/NetWireCodecSound.lean"
  "verify/lean/TaggedGuardBubbleSound.lean"
  "verify/lean/ClosureEnvCaptureSound.lean"
  "verify/lean/Arm64PeepholeMaddSound.lean"
  "verify/lean/MonotoneFixCalmBarrierSound.lean"
  "verify/lean/SparseCsrSpMvSound.lean"
  "verify/lean/SlpAvx2FmaSound.lean"
  "verify/lean/FieldStealCowElideSound.lean"
  "verify/lean/BitsetRoaringAlgebraSound.lean"
  "verify/lean/FlatArrCowUniqSound.lean"
  "verify/lean/InPlaceContractFipSound.lean"
  "verify/lean/DominatedBorrowSliceSound.lean"
  "verify/lean/MlKemNttRingSound.lean"
  "verify/lean/SelfTcoInlineSound.lean"
  "verify/lean/PgoColdLayoutSound.lean"
  "verify/lean/BumpArenaMarkResetSound.lean"
)

cd "${REPO_ROOT}"

for proof in "${PROOF_FILES[@]}"; do
  if [ ! -f "${proof}" ]; then
    echo "ERROR: missing Lean proof file: ${proof}" >&2
    exit 1
  fi
  echo "==> Checking ${proof} (lean --trust=0 -DwarningAsError=true)..."
  lean --trust=0 -DwarningAsError=true "${proof}"
  echo "    PASS: ${proof}"
done

echo "==> All ${#PROOF_FILES[@]} Lean 4 soundness proof files verified cleanly."
