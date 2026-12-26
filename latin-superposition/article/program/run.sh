#!/bin/sh
# Reproduces results.txt (needs g++ and Python 3). The seeds are fixed.
set -e
for f in superpose conjugates conjugates_exact; do g++ -O3 -std=c++17 -o $f $f.cpp; done
{ echo "== superpose.cpp, 100000 samples, seed 1"; ./superpose 100000 1
  echo "== check_exact.py"; python3 check_exact.py
  echo "== conjugates.cpp, 20000 samples, seed 1 (T transpose, RS rows-symbols, CS columns-symbols, C3 cyclic)"; ./conjugates 20000 1
  echo "== conjugates_exact.cpp"; ./conjugates_exact
  echo "== transpose_small.py"; python3 transpose_small.py; } > results.txt
rm -f superpose superpose.exe conjugates conjugates.exe conjugates_exact conjugates_exact.exe
