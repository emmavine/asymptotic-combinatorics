#!/bin/sh
# 8 seeds x 15000 samples, g = N/2, k = 3 (out-of-sample test of the second-order fit)
for N in 42; do
  for s in 11 12 13 14 15 16 17 18; do ./field_mc2.exe g_${N}_$((N/2)).txt 3 15000 $s > results/field_${N}_$s.txt & done
  wait
  cat results/field_${N}_*.txt | awk -v N=$N '{r+=$6; e+=$8*$8; n++} END {printf "N=%d pooled ratio %.4f +- %.4f\n", N, r/n, sqrt(e)/n}'
done
