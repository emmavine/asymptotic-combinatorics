# The intermediate estimate of the numerics section (k = 3)

`field_series.py` computes the formal first-order expansion (diagrams); `series_exact.py`, `series_a.py`, `series_b.py` compare it with exact values and give the coefficients. `mkg.py N g seed` writes a random regular host (needs networkx). `field_mc.cpp` and `field_mc2.cpp` average, over random labellings, the product of hafnians; compile them as `field_mc.exe`, `field_mc2.exe`, then run `run_field.sh` (N = 24, 30, 36) and `run_field2.sh` (N = 42). The hosts used are the files `g_N_g.txt`; raw outputs are in `results/`. Comments may be in French.

`series_a.py` (p = 0.5 and 0.8) reads several `g_N_g.txt` hosts, all included here. The 1/N^2 coefficient used in `series_b.py` (213) is fitted on N = 24, 30, 36; N = 42 is not used in the fit.
