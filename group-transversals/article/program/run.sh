#!/bin/bash
# Exact counts (about one minute) and test of the paths (a few seconds).
g++ -O2 -o count_partitions count_partitions.cpp && ./count_partitions > count_partitions_results.txt
python check_paths.py > check_paths_results.txt
