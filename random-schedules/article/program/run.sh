#!/bin/sh
# Reproduces the simulations of the article (arguments: N samples loops sweeps seed). About half an hour on two cores.
g++ -O2 -std=c++17 -o simulate simulate.cpp || exit 1
for c in "8 200000 10 6 108" "8 200000 10 6 201" "8 200000 10 6 202" "8 200000 10 6 203" \
         "10 400000 10 6 101" "12 200000 10 6 112" "16 150000 10 5 116" "24 100000 10 4 124" \
         "32 60000 10 3 132" "40 40000 10 3 140" "60 15000 10 2 160"; do
  set -- $c
  ./simulate "$1" "$2" "$3" "$4" "$5" > "sample_$1_$5.txt"
  python summarize.py "$1" "sample_$1_$5.txt"
done
