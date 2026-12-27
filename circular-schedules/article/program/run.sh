#!/bin/sh
# Reproduces results.txt. Arguments of sample: N samples loops sweeps seed.
python k8.py
python kernel.py
python ratio.py
g++ -O2 -std=c++17 -o sample sample.cpp || exit 1
for c in "10 2000 10 6 210" "12 2000 10 6 212" "16 1000 10 5 216" "20 1000 10 5 220" "30 500 10 4 230" \
         "46 200 10 3 246" "64 100 10 3 264" "100 30 10 2 300"; do
  set -- $c
  ./sample "$1" "$2" "$3" "$4" "$5" 2>/dev/null | python analyse.py "$1"
done
