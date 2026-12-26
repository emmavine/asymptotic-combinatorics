#!/bin/sh
# Reproduces results.txt (needs g++ and Python 3). The seeds are fixed.
set -e
g++ -O3 -std=c++17 -o spectrum spectrum.cpp
{ echo "== spectrum.cpp, 100 sweeps, seed 1"
  for a in "7 z" "7 r" "8 e" "8 r" "9 z" "9 r" "11 z" "11 r" "13 z" "13 r"; do ./spectrum $a 100 1; done
  echo "== check_small.py"; python3 check_small.py; } > results.txt
rm -f spectrum spectrum.exe
