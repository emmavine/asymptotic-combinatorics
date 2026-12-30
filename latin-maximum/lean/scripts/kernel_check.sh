#!/usr/bin/env bash
# After the build, replay one proof module at a time with leanchecker.
# --list prints the selection without replay. --part K/N selects one of N disjoint parts.
set -euo pipefail
cd "$(dirname "$0")/.."

usage() {
  echo "Usage: bash scripts/kernel_check.sh [--list] [--part K/N]" >&2
  exit 2
}

list=false
part=1
parts=1
if [[ ${1-} == --list ]]; then list=true; shift; fi
if (( $# )); then
  [[ $# == 2 && $1 == --part && $2 =~ ^([1-9][0-9]{0,2})/([1-9][0-9]{0,2})$ ]] || usage
  part=${BASH_REMATCH[1]}
  parts=${BASH_REMATCH[2]}
  (( part <= parts && parts <= 353 )) || usage
fi

files=$(find NearTransversals PerfectCovers -type f -name '*.lean' | LC_ALL=C sort)
modules=()
while IFS= read -r file; do
  stem=${file%.lean}
  if [[ -d "$stem" ]]; then
    echo "A module is also a directory: $stem" >&2
    exit 1
  fi
  modules+=("${stem//\//.}")
done <<< "$files"
test -s Solution.lean
modules+=(Solution)
if (( ${#modules[@]} != 353 )); then
  echo "Expected 352 library modules and Solution" >&2
  exit 1
fi

selected=()
for index in "${!modules[@]}"; do
  if (( index % parts == part - 1 )); then selected+=("${modules[index]}"); fi
done
if [[ "$list" == true ]]; then
  printf '%s\n' "${selected[@]}"
  exit 0
fi

total=${#selected[@]}
done_count=0
for mod in "${selected[@]}"; do
  done_count=$((done_count + 1))
  started=$SECONDS
  echo "[$done_count/$total] $mod"
  lake env leanchecker "$mod"
  echo "Accepted in $((SECONDS - started)) s"
done
echo "== The kernel accepted all $total selected modules (${SECONDS} s)"
