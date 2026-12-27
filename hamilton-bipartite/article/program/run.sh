#!/bin/sh
# Reproduces results.txt (needs g++ with OpenMP and Python 3 with numpy). In the programs the order is called m.
# Simulations are stopped after a given time, so the numbers of samples depend on the machine.
set -e
for f in exact_count estimate rho decoupling_mc; do g++ -O3 -march=native -fopenmp -o $f $f.cpp; done
{ echo "== exact_count.cpp: HD_n"; for n in 4 5 6 7 8; do ./exact_count $n; done
  echo "== estimate.cpp: D_n/(L_n (e/n)^[n/2]), eight runs for each order"
  for n in 9 10 11; do for s in 11 12 13 14 15 16 17 18; do ./estimate $n 55 $s; done; done
  echo "== rho.cpp"; for a in "8 4" "8 5" "8 6" "11 5" "11 6" "11 8"; do ./rho $a 50 1; done
  echo "== check_forest.py"; python3 check_forest.py; echo "== check_ratio.py"; python3 check_ratio.py 8; echo "== check_lemmas.py"; python3 check_lemmas.py; echo "== parity_exact.py"; python3 parity_exact.py
  echo "== decoupling_mc.cpp"; for s in 1 2 3 4 5 6 7; do ./decoupling_mc 4 16 50 $s; done; for s in 1 2 3 4; do ./decoupling_mc 4 16 40 $s 1; done; } > results.txt
rm -f exact_count estimate rho decoupling_mc exact_count.exe estimate.exe rho.exe decoupling_mc.exe
