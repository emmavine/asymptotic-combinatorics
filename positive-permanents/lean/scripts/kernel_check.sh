#!/usr/bin/env bash
# Second check by the kernel: `leanchecker` reads the compiled files and submits every declaration to the kernel again.
# Run it after the build (`bash check.sh`).
#
#   bash scripts/kernel_check.sh                          all modules, one after the other
#   bash scripts/kernel_check.sh --part 2/4               a fixed quarter of the modules (every fourth one, from the second)
#   bash scripts/kernel_check.sh PositivePermanents.Main ...       only the given modules
#
# Do not run `leanchecker PositivePermanents`: it checks all modules whose name begins with that name at the same time, and can exhaust the memory.
# `Solution` contains only imports, and `Challenge` only the statements to be proved: they are not in the list.
set -uo pipefail
cd "$(dirname "$0")/.."

part=1; parts=1
if [ "${1:-}" = "--part" ]; then
  if ! [[ "${2:-}" =~ ^([1-9][0-9]*)/([1-9][0-9]*)$ ]]; then echo "usage: --part i/n"; exit 2; fi
  part=${BASH_REMATCH[1]}; parts=${BASH_REMATCH[2]}; shift 2
  if [ "$part" -gt "$parts" ] || [ $# -gt 0 ]; then echo "usage: --part i/n, with i at most n, and nothing else"; exit 2; fi
fi

if [ $# -gt 0 ]; then
  modules=("$@")
else
  modules=(); k=0
  while IFS= read -r f; do
    m=${f%.lean}
    if [ $((k % parts)) -eq $((part - 1)) ]; then modules+=("${m//\//.}"); fi
    k=$((k + 1))
  done < <(find NearTransversals PerfectCovers SteinerMatchings ArrayPermanents PositivePermanents -name '*.lean' | LC_ALL=C sort)
fi

total=${#modules[@]}; i=0; failed=()
if [ "$total" -eq 0 ]; then echo "FAILED: no module"; exit 1; fi
for m in "${modules[@]}"; do
  i=$((i + 1)); start=$SECONDS
  if out=$(lake env leanchecker "$m" 2>&1); then
    echo "[$i/$total] $m: accepted ($((SECONDS - start)) s)"
  else
    echo "[$i/$total] $m: FAILED"; echo "$out"; failed+=("$m")
  fi
done

if [ ${#failed[@]} -gt 0 ]; then
  echo "FAILED: ${#failed[@]} of $total modules: ${failed[*]}"; exit 1
fi
echo "== The kernel accepted all $total modules of this run (${SECONDS} s)"
