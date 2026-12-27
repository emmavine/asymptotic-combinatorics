#!/bin/sh
# Reproduces results.txt (needs g++ and Python 3 with numpy). Seeds are fixed; the number of samples depends on the machine,
# since each simulation is stopped after a given time.
set -e
g++ -O3 -std=c++17 -o exact exact.cpp; g++ -O3 -std=c++17 -o simulate simulate.cpp
{ echo "== exact.cpp"; ./exact; echo "== check_formula.py"; python3 check_formula.py
  echo "== simulate.cpp"; for n in 20 21 40 41 60; do ./simulate jm $n 55 1; done; for n in 60 61 120 240 400; do ./simulate seq $n 55 1; done; } > results.txt
rm -f exact simulate exact.exe simulate.exe
