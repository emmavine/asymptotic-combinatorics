#!/usr/bin/env bash
# After the build, replay the proofs with leanchecker.
# --list shows the modules, --targets shows the actual prefix arguments.
# --part K/N selects one of N disjoint parts. Bash 4 or newer is required.
set -euo pipefail
cd "$(dirname "$0")/.."

usage() {
  echo "Usage: bash scripts/kernel_check.sh [--list|--targets] [--part K/N]" >&2
  exit 2
}

mode=run
part=1
parts=1
case "${1-}" in
  --list) mode=list; shift ;;
  --targets) mode=targets; shift ;;
esac
if (( $# )); then
  [[ $# == 2 && $1 == --part && $2 =~ ^([1-9][0-9]{0,2})/([1-9][0-9]{0,2})$ ]] || usage
  part=${BASH_REMATCH[1]}
  parts=${BASH_REMATCH[2]}
  (( part <= parts )) || usage
fi

# In Lean 4.36.0 a module argument also selects all its descendants.
# Reading is both a module with declarations and a directory of modules.
# Give each entire subtree to a single invocation, including its root.
declare -A members sizes
prefixes=()
leaves=()
files=$(find NearTransversals PerfectCovers SteinerMatchings ArrayPermanents -type f -name '*.lean' | LC_ALL=C sort)
test -s Solution.lean
files+=$'\n'Solution.lean
total=0
while IFS= read -r file; do
  stem=${file%.lean}
  [[ "$stem" =~ ^[A-Za-z_][A-Za-z0-9_]*(/[A-Za-z_][A-Za-z0-9_]*)*$ ]] || exit 1
  name=${stem//\//.}
  root=$stem
  while [[ "$stem" == */* ]]; do
    stem=${stem%/*}
    if [[ -f "$stem.lean" ]]; then root=$stem; fi
  done
  key=${root//\//.}
  if [[ -z ${sizes[$key]+set} ]]; then
    sizes[$key]=0
    members[$key]=''
    if [[ -d "$root" ]]; then prefixes+=("$key"); else leaves+=("$key"); fi
  fi
  sizes[$key]=$(( ${sizes[$key]} + 1 ))
  members[$key]+="$name"$'\n'
  total=$((total + 1))
done <<< "$files"
if (( total != 609 )); then
  echo "Expected 608 library modules and Solution" >&2
  exit 1
fi

# Allocate subtrees first, then put each leaf in a smallest part.
targets=("${prefixes[@]}" "${leaves[@]}")
(( parts <= ${#targets[@]} )) || usage
counts=()
selected=()
for ((i=1; i<=parts; i++)); do counts[i]=0; done
for key in "${targets[@]}"; do
  smallest=1
  for ((i=2; i<=parts; i++)); do
    if (( counts[i] < counts[smallest] )); then smallest=$i; fi
  done
  counts[smallest]=$(( counts[smallest] + ${sizes[$key]} ))
  if (( smallest == part )); then selected+=("$key"); fi
done

if [[ "$mode" == targets ]]; then
  printf '%s\n' "${selected[@]}"
  exit 0
fi
if [[ "$mode" == list ]]; then
  for key in "${selected[@]}"; do printf '%s' "${members[$key]}"; done
  exit 0
fi

export LEAN_NUM_THREADS=1
done_count=0
for key in "${selected[@]}"; do
  echo "Replaying $key (${sizes[$key]} modules)"
  if ! report=$(lake env leanchecker --verbose "$key" 2>&1); then
    printf '%s\n' "$report" >&2
    exit 1
  fi
  expected=$(printf '%s' "${members[$key]}" | LC_ALL=C sort)
  actual=$(printf '%s\n' "$report" | tr -d '\r' | sed -n 's/^replaying //p' | LC_ALL=C sort)
  if [[ "$actual" != "$expected" ]]; then
    printf 'Unexpected replay inventory for %s\n%s\n' "$key" "$report" >&2
    exit 1
  fi
  done_count=$((done_count + ${sizes[$key]}))
  echo "Accepted $done_count of ${counts[part]} modules"
done
(( done_count == counts[part] ))
echo "== The kernel accepted all $done_count selected modules (${SECONDS} s)"
