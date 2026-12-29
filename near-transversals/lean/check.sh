#!/usr/bin/env bash
# Build the proof library and compare the four statements and their definitions.
# A second pass through the kernel is available in scripts/kernel_check.sh.
set -euo pipefail
cd "$(dirname "$0")"

echo "== 1. Scan the proof sources"
# The four exercises in Challenge.lean have their own check at step 3.
if grep -rnE '\b(sorry|admit|axiom|native_decide|skipKernelTC|unsafe|implemented_by|extern|opaque)\b' \
    --include='*.lean' NearTransversals Solution.lean; then
  echo "FAILED. Check the lines above."
  exit 1
else
  status=$?
  if [ "$status" -ne 1 ]; then exit "$status"; fi
fi

echo "== 2. Build the library and both entry points"
lake build NearTransversals Challenge Solution 2>&1 | awk '
  {print}
  /declaration uses .sorry/ && !/Challenge\.lean/ {bad=1}
  END {if (bad) exit 1}
'

echo "== 3. Compare definitions and theorem statements"
lake env lean scripts/CompareStatement.lean

echo "== 4. Check proof bodies and axioms"
lake env lean scripts/PrintAxioms.lean

echo "== All checks passed"
