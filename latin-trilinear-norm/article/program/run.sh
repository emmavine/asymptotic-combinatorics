#!/bin/sh
# Reproduces results.txt (needs g++ and Python 3). The seeds are fixed.
set -e
g++ -O3 -std=c++17 -o trilinear trilinear.cpp
{ echo "== trilinear.cpp"
  ./trilinear 8 20 400 11; ./trilinear 16 20 400 12; ./trilinear 32 10 400 13; ./trilinear 64 5 600 14; ./trilinear 128 3 600 15
  for n in 8 16 32 64 128; do ./trilinear $n 1 200 1 cyclic; done
  echo "== check_three_rows.py"; python3 check_three_rows.py; } > results.txt
rm -f trilinear trilinear.exe
