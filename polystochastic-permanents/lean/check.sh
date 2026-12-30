#!/usr/bin/env bash
# Run from a standalone copy. The exercises live in Challenge.lean.
set -euo pipefail
cd "$(dirname "$0")"

usage() {
  echo "Usage: bash check.sh [--sources-only | --stage LIBRARY | --list-stage LIBRARY]" >&2
  exit 2
}

libraries=(NearTransversals PerfectCovers SteinerMatchings ArrayPermanents)
mode=all
stage=3
case "$#" in
  0) ;;
  1) [[ "$1" == --sources-only ]] || usage; mode=scan ;;
  2)
    case "$1" in
      --list-stage) mode=list ;;
      --stage) mode=stage ;;
      *) usage ;;
    esac
    stage=0
    while (( stage < 4 )) && [[ "$2" != "${libraries[stage]}" ]]; do
      stage=$((stage + 1))
    done
    (( stage < 4 )) || usage
    ;;
  *) usage ;;
esac

sources() {
  find "$1" -type f -name '*.lean' | LC_ALL=C sort
  if [[ "$1" == ArrayPermanents ]]; then printf '%s\n' Challenge.lean Solution.lean; fi
}
if [[ "$mode" == list ]]; then
  sources "${libraries[stage]}"
  exit 0
fi

echo "== Scanning the proof sources"
for file in Challenge.lean Solution.lean scripts/CompareStatement.lean scripts/PrintAxioms.lean; do
  test -s "$file"
done
if grep -rnE --include='*.lean' \
    '\b(sorry|sorryAx|admit|axiom|native_decide|skipKernelTC|unsafe|implemented_by|extern|opaque|run_cmd)\b|^[[:space:]]*((private|public|protected|noncomputable)[[:space:]]+)*partial[[:space:]]' \
    "${libraries[@]}" Solution.lean; then
  echo "Unexpected construct in the proof sources" >&2
  exit 1
else
  status=$?
  if (( status != 1 )); then exit "$status"; fi
fi
if [[ $(grep -cE '^  sorry$' Challenge.lean) != 11 ]]; then
  echo "Expected exactly eleven exercises" >&2
  exit 1
fi
if [[ "$mode" == scan ]]; then
  echo "== Source scan passed"
  exit 0
fi

# In the staged workflow, each runner receives only the completed earlier
# libraries. Require all three module parts and reject stale later objects.
verify_stage() {
  local finished=$1 i name file object ext
  for i in 0 1 2 3; do
    name=${libraries[i]}
    while IFS= read -r file; do
      object=".lake/build/lib/lean/${file%.lean}.olean"
      for ext in '' .server .private; do
        if (( i < finished )); then
          [[ -s "$object$ext" ]] || { echo "Missing $object$ext" >&2; exit 1; }
        else
          [[ ! -e "$object$ext" ]] || { echo "Unexpected $object$ext" >&2; exit 1; }
        fi
      done
    done < <(sources "$name")
  done
}

if [[ "$mode" == stage ]]; then
  verify_stage "$stage"
  targets=("${libraries[stage]}")
else
  targets=("${libraries[@]}")
fi
if (( stage == 3 )); then targets+=(Challenge Solution); fi
echo "== Building ${targets[*]}"
lake build "${targets[@]}" 2>&1 | awk '
  { print }
  /declaration uses .sorry/ && !/Challenge[.]lean/ { bad = 1 }
  END { if (bad) exit 1 }
'
verify_stage "$((stage + 1))"
if (( stage < 3 )); then
  echo "== Library build complete"
  exit 0
fi

echo "== Comparing the compiled statements and definitions"
lake env lean scripts/CompareStatement.lean

echo "== Checking the axioms and the compiled proof declarations"
lake env lean scripts/PrintAxioms.lean

echo "== All checks passed"
