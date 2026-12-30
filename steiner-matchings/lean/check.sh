#!/usr/bin/env bash
# Run from a standalone copy. The exercise statements live in Challenge.lean.
set -euo pipefail
cd "$(dirname "$0")"

if (( $# > 1 )) || [[ $# == 1 && ${1-} != --sources-only ]]; then
  echo "Usage: bash check.sh [--sources-only]" >&2
  exit 2
fi

echo "== Scanning the proof sources"
for file in Challenge.lean Solution.lean scripts/CompareStatement.lean scripts/PrintAxioms.lean; do
  test -s "$file"
done
if grep -rnE --include='*.lean' \
    '\b(sorry|admit|axiom|native_decide|skipKernelTC|unsafe|implemented_by|extern|opaque)\b' \
    NearTransversals SteinerMatchings Solution.lean; then
  echo "Unexpected construct in the proof sources" >&2
  exit 1
else
  status=$?
  if (( status != 1 )); then exit "$status"; fi
fi
if [[ ${1-} == --sources-only ]]; then
  echo "== Source scan passed"
  exit 0
fi

echo "== Building the proof and both interfaces"
lake build NearTransversals SteinerMatchings Challenge Solution 2>&1 | awk '
  { print }
  /declaration uses .sorry/ && !/Challenge[.]lean/ { bad = 1 }
  END { if (bad) exit 1 }
'

echo "== Comparing the compiled statements and definitions"
lake env lean scripts/CompareStatement.lean

echo "== Checking the axioms and the compiled proof declarations"
lake env lean scripts/PrintAxioms.lean

echo "== All checks passed"
