#!/usr/bin/env bash
# Run in a standalone checkout. A separate optional kernel replay is
# available through scripts/kernel_check.sh after this command succeeds.
set -euo pipefail
cd "$(dirname "$0")"

echo "== Scanning the local proof sources"
python3 -I scripts/check_sources.py

echo "== Building the proof libraries and separate entry points"
lake build ArcMarginals Decomp SpectralFactors Challenge Solution

echo "== Comparing Challenge with the theorems imported by Solution"
lake env lean scripts/CompareStatement.lean

echo "== Checking the declarations and axioms of Solution"
lake env lean scripts/PrintAxioms.lean

echo "== All checks passed"
