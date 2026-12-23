#!/usr/bin/env bash
# Builds everything, then checks the axioms and the statement.
# The second check by the kernel is separate, because it takes longer: scripts/kernel_check.sh
set -euo pipefail
cd "$(dirname "$0")"

echo "== 1. No sorry, admit, axiom, native_decide or skipKernelTC in the sources"
# The word "axiom" occurs in comments of the third-party files, so only declarations are searched for.
if grep -rnE '\b(sorry|admit|native_decide|skipKernelTC)\b|^[[:space:]]*(@\[[^]]*\][[:space:]]*)?((private|protected|noncomputable|unsafe)[[:space:]]+)*axiom[[:space:]]' \
    --include='*.lean' ArcMarginals Audit ArcMarginals.lean Audit.lean; then
  echo "FAILED: see the lines above"; exit 1
fi

echo "== 2. Build"
log=$(mktemp)
lake build ArcMarginals Audit 2>&1 | tee "$log"
if grep -q "declaration uses .sorry" "$log"; then echo "FAILED: sorry"; exit 1; fi
rm -f "$log"

echo "== 3. Statement and axioms"
lake env lean scripts/PrintAxioms.lean

echo "== All checks passed"
