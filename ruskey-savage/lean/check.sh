#!/usr/bin/env bash
# Builds everything, then checks the axioms and the statement.
# The second check by the kernel is separate, because it takes longer: scripts/kernel_check.sh
set -euo pipefail
cd "$(dirname "$0")"

echo "== 1. No sorry, admit, axiom, native_decide or skipKernelTC in the sources"
if grep -rnwE 'sorry|admit|axiom|native_decide|skipKernelTC' --include='*.lean' RuskeySavage Audit Tests RuskeySavage.lean Audit.lean Tests.lean; then
  echo "FAILED: see the lines above"; exit 1
fi

echo "== 2. Build"
log=$(mktemp)
lake build RuskeySavage Audit Tests 2>&1 | tee "$log"
if grep -q "declaration uses .sorry" "$log"; then echo "FAILED: sorry"; exit 1; fi
rm -f "$log"

echo "== 3. Statement, equivalence and axioms"
lake env lean scripts/PrintAxioms.lean

echo "== All checks passed"
