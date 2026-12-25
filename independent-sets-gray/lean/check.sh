#!/usr/bin/env bash
# Builds everything, then checks the axioms and the statement.
# The second check by the kernel is separate, because it takes longer: scripts/kernel_check.sh
set -euo pipefail
cd "$(dirname "$0")"

echo "== 1. No sorry, admit, axiom, native_decide or skipKernelTC in the sources"
# Challenge.lean is left out: its "sorry" are the statements to be proved.
# The word "axiom" occurs in comments of the third-party files, so only declarations are searched for.
if grep -rnE '\b(sorry|admit|native_decide|skipKernelTC)\b|^[[:space:]]*(@\[[^]]*\][[:space:]]*)?((private|protected|noncomputable|unsafe)[[:space:]]+)*axiom[[:space:]]' \
    --include='*.lean' IndepGray IndepPos ArcMarginals Ruskey Audit IndepGray.lean IndepPos.lean Audit.lean Solution.lean; then
  echo "FAILED: see the lines above"; exit 1
fi

echo "== 2. Build"
log=$(mktemp)
lake build IndepGray IndepPos Audit Challenge Solution 2>&1 | tee "$log"
if grep "declaration uses .sorry" "$log" | grep -v "Challenge.lean" | grep -q .; then echo "FAILED: sorry"; exit 1; fi
rm -f "$log"

echo "== 3. The statements of Challenge.lean are those which are proved"
lake env lean scripts/CompareStatement.lean

echo "== 4. Axioms"
lake env lean scripts/PrintAxioms.lean

echo "== All checks passed"
