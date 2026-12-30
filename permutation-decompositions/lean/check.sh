#!/usr/bin/env bash
# Run in a separate checkout with the pinned toolchain and Mathlib installed.
set -euo pipefail
cd "$(dirname "$0")"
export LC_ALL=C

echo "== Scan proof sources"
# The five exercises in Challenge are separate from the proof.
roots=(ArcMarginals Decomp PermutationDecompositions)
# Two documentation comments in the reused library end with the word 'axiom'.
# The environment scan below rejects any declared axiom, with or without a comment.
pattern='\b(sorry|admit|native_decide|skipKernelTC|unsafe|implemented_by|extern|opaque)\b|\baxiom\b([^.].*|$)'
if grep -rnE --include='*.lean' "$pattern" "${roots[@]}" Solution.lean; then
  echo "Unexpected proof source above" >&2
  exit 1
else
  rc=$?
  if [ "$rc" -ne 1 ]; then exit "$rc"; fi
fi
printf '%s\n' "== Build all proof libraries, statements and solution"
lake build "${roots[@]}" Challenge Solution
echo "== Compare statements and definitions"
lake env lean scripts/CompareStatement.lean
echo "== Check the proof dependencies"
lake env lean scripts/PrintAxioms.lean
echo "== All checks passed"
