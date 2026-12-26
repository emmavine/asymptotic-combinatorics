#!/bin/sh
# Reproduces the data of the paper (a few minutes). Arguments of simulate: n, samples, visits per sample, burn-in, seed.
for f in exact_law simulate relative_entropy; do g++ -O2 -std=c++17 -o $f $f.cpp || exit 1; done
echo "== exact laws"; ./exact_law 4 0; ./exact_law 5 0; ./exact_law 6 1; ./exact_law 7 1
echo "== exact checks"; python check_identities.py; python check_lemmas.py
echo "== relative entropies and product of means"; for n in 3 4 5 6; do ./relative_entropy $n; done
echo "== simulations (exact values for n = 5, 6: means 25/7 and 405/49)"
for a in "5 200000 25 1000 5" "6 200000 36 1000 6" "8 1000000 40 5000 8" "10 800000 50 5000 10" "12 500000 72 5000 12" \
         "16 200000 128 10000 16" "20 120000 200 10000 20" "24 70000 288 20000 24" "32 25000 512 40000 32" \
         "40 20000 800 60000 40" "40 10000 1600 60000 41"; do ./simulate $a; done
