#!/usr/bin/env bash
# Second check by the kernel: `leanchecker` reads the compiled files and submits every declaration to the kernel again.
# Run it after the build (`bash check.sh`).
#
#   bash scripts/kernel_check.sh                          all modules, one after the other
#   bash scripts/kernel_check.sh Discrepancy.Main ...        only the given modules
#
# Do not run `leanchecker OneFactorizations`: it checks all modules whose name begins with that name at the same time, and can
# exhaust the memory. For this reason the modules whose name is also the name of a folder are left out here. They contain
# only imports; `scripts/PrintAxioms.lean` checks that they contain no declaration.
set -uo pipefail
cd "$(dirname "$0")/.."

if [ $# -gt 0 ]; then
  modules=("$@")
else
  modules=()
  while IFS= read -r f; do
    m=${f%.lean}
    [ -d "$m" ] || modules+=("${m//\//.}")
  done < <(find OneFactorizations Sequential Schedules LatinSeq Intercalates Spectre SpectreKN Discrepancy Discrepancy.lean DiscrepancyKN DiscrepancyKN.lean -name '*.lean' | LC_ALL=C sort)
fi

total=${#modules[@]}; i=0; failed=()
for m in "${modules[@]}"; do
  i=$((i + 1)); start=$SECONDS
  if [ -d "${m//.//}" ]; then
    echo "[$i/$total] $m: left out, it is also the name of a folder"; failed+=("$m"); continue
  fi
  if out=$(lake env leanchecker "$m" 2>&1); then
    echo "[$i/$total] $m: accepted ($((SECONDS - start)) s)"
  else
    echo "[$i/$total] $m: FAILED"; echo "$out"; failed+=("$m")
  fi
done

if [ ${#failed[@]} -gt 0 ]; then
  echo "FAILED: ${#failed[@]} of $total modules: ${failed[*]}"; exit 1
fi
echo "== The kernel accepted all $total modules (${SECONDS} s)"
