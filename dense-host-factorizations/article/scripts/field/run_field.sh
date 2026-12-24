#!/bin/sh
# 8 seeds x 20000 samples, g = N/2, k = 3
for N in 24 30 36; do
  python mkg.py $N $((N/2)) 1
  for s in 11 12 13 14 15 16 17 18; do ./field_mc.exe g_${N}_$((N/2)).txt 3 20000 $s > results/field_${N}_$s.txt & done
  wait
  cat results/field_${N}_*.txt | awk -v N=$N '{split($0,a," "); r+=$6; e+=$8*$8; n++} END {printf "N=%d pooled ratio %.4f +- %.4f\n", N, r/n, sqrt(e)/n}'
done
