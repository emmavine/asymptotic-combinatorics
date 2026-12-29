#!/usr/bin/env bash
# Run after bash check.sh. Each call to leanchecker handles one proof module.
# Bash usage
#   bash scripts/kernel_check.sh
#   bash scripts/kernel_check.sh --part 1/2
#   bash scripts/kernel_check.sh NearTransversals.SteinerEstimates
# Solution contains only imports. The exercises in Challenge are excluded.
set -euo pipefail
cd "$(dirname "$0")/.."

part=1
parts=1
if [ "${1:-}" = "--part" ]; then
  if ! [[ "${2:-}" =~ ^([1-9][0-9]*)/([1-9][0-9]*)$ ]]; then
    echo "usage: --part i/n"
    exit 2
  fi
  part=${BASH_REMATCH[1]}
  parts=${BASH_REMATCH[2]}
  shift 2
  if [ "$part" -gt "$parts" ] || [ "$#" -gt 0 ]; then
    echo "usage: --part i/n with 1 <= i <= n and no other arguments"
    exit 2
  fi
fi

if [ "$#" -gt 0 ]; then
  modules=("$@")
else
  modules=()
  k=0
  files=$(find NearTransversals -type f -name '*.lean' | LC_ALL=C sort)
  while IFS= read -r f; do
    m=${f%.lean}
    if [ $((k % parts)) -eq $((part - 1)) ]; then
      modules+=("${m//\//.}")
    fi
    k=$((k + 1))
  done <<< "$files"
  if [ "$k" -ne 185 ]; then
    echo "FAILED. Expected 185 proof modules and found $k."
    exit 1
  fi
fi

total=${#modules[@]}
i=0
failed=()
if [ "$total" -eq 0 ]; then
  echo "FAILED. No module selected."
  exit 1
fi
for m in "${modules[@]}"; do
  i=$((i + 1))
  start=$SECONDS
  if ! [[ "$m" =~ ^NearTransversals\.[A-Za-z0-9_]+$ ]] || [ ! -f "${m//.//}.lean" ]; then
    echo "Invalid proof module $m"
    exit 2
  fi
  if out=$(lake env leanchecker "$m" 2>&1); then
    echo "[$i/$total] $m accepted ($((SECONDS - start)) s)"
  else
    echo "[$i/$total] $m FAILED"
    echo "$out"
    failed+=("$m")
  fi
done

if [ ${#failed[@]} -gt 0 ]; then
  echo "FAILED. ${#failed[@]} of $total modules failed (${failed[*]})."
  exit 1
fi
echo "== The kernel accepted all $total modules of this run (${SECONDS} s)"
