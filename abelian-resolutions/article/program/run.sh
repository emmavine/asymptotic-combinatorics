#!/bin/sh
# Programs for "Counting resolutions of projective and affine geometries, and of triple systems with an abelian quotient".
# Each run takes at most one minute and little memory. The results obtained are in the .txt files.
g++ -O2 -o resolutions_small resolutions_small.cpp
./resolutions_small 2 2      # PG(3,2): 56 parallel classes, 240 resolutions
./resolutions_small 3 2      # AG(2,3): 4 parallel classes, 1 resolution
./resolutions_small 3 3 50   # AG(3,3): 17641 parallel classes; the count of the resolutions is NOT complete (lower bound)
python check_paths_onepoint.py   # the paths of Section 8.2
python check_displacements.py    # the moves of Section 5.2
python netto_gap.py              # the norms of Section 9.7
