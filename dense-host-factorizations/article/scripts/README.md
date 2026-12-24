# Numerical checks (section "Numerical checks" of the article)

Python 3 with numpy, and a C++ compiler. The scripts call `sis_count.exe` in this folder:

    g++ -O3 -march=native -o sis_count.exe sis_count.cpp

(on Windows with MinGW we used `-static -D__USE_MINGW_ANSI_STDIO=1` as well; elsewhere the file name may be kept as is).

The `run_*.py` scripts **append** to the files in `results/`. Move the provided files away before a new run, otherwise records are duplicated.

Order of the commands (arguments `N g samples [chunks]`; the number of samples is per chunk):

1. `python complete_graph_check.py` : Theorem A(iii) against the exact counts for `K_N`, `N <= 14`.
2. `python run_exact.py N g` for `(12,6)`, `(14,7)`, `(12,8)` : sampler against exact counts (20000 samples).
3. `python run_mc.py hosts N g n [chunks]` : `14 7 100000`, `16 8 60000`, `18 9 20000`, `20 10 10000`, `16 12 40000`, `20 15 4000 2`, `22 11 3000 2`, `24 12 1000 3`.
4. `python run_mc.py regular N N-1 n 2`, `N = 10,...,18`, `n = 100000, 60000, 40000, 20000, 8000` : hosts close to the complete graph (not quoted in the article).
5. `python run_many.py N n` : 24 random regular hosts, `g = N/2`; `10 40000`, `12 40000`, `14 40000`, `16 30000`, `18 10000`, `20 3000`.
6. `python analyze.py` (slopes, errors, `results/pente.svg`) and `python coefficient.py` (fitted exponent).

Sampling seeds are fixed in the scripts. Comments are in French. Notation: `T` or `logT` is the number (or its logarithm) of ordered one-factorizations, `Col(G)` in the article; `logZ` is `log Z(G)`; `gamma` is `gamma_*`; `D1 = logT - (g-1) logZ`. Host names: `alea` random regular, `circ_alea` random circulant, `paley_double` Paley(q)[K2], `presque_biparti` nearly bipartite, `biparti_temoin` bipartite control.
