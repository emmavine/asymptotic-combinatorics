# Programs for the numerical section

These programs compute the numbers of Section 10 (Tables 3, 4, 5 and 6) of the article
"Factorizations of the complete graph with at most two factors of unbounded degree".
R(d_1, ..., d_r) is the number of ordered partitions of the edge set of K_N into spanning
regular subgraphs of degrees d_1, ..., d_r (so d_1 + ... + d_r = N - 1). Every program prints,
for each list, log R - log Phi and eps_num = log R - log Phi - (1/N) sum_i u(d_i), with
Phi and u as in the article. No program uses random numbers except `factor_sampler`, which
takes its seed on the command line.

| file | language | what it does | used for |
|---|---|---|---|
| `count_factorizations.cpp` | C++17 | exact count by elimination of the vertices, 128-bit integers, 8 threads, N <= 14 | all exact values of Tables 3, 5 and 6 |
| `reproduce_exact_tables.py` | Python 3 | runs `count_factorizations` on every row of Tables 3, 5 and 6 | `output/exact_tables.txt` |
| `one_large_exact.py` | Python 3 | independent exact count (same method, arbitrary-precision integers) | Table 5, except three rows at N = 14 |
| `bruteforce_check.py` | Python 3 | explicit enumeration of all factors, N <= 8, compared with `one_large_exact.py` | check of `one_large_exact.py` |
| `factor_sampler.cpp` | C++17 | exact recursion over factors (small N), and the unbiased estimator of Section 10 | Table 4 |
| `run_factor_sampler.py` | Python 3 | runs `factor_sampler` on the lists of Table 4 and on lists with known exact values | `output/factor_sampler_results.md` |

## Build and run

```
g++ -O2 -std=c++17 -pthread -o count_factorizations count_factorizations.cpp
./count_factorizations 12 1 2 2 2 2 2
python reproduce_exact_tables.py ./count_factorizations > output/exact_tables.txt

python one_large_exact.py            # checks, then the cases (stops each case after 900 s)
python one_large_exact.py one 12 1 1 1 1 1 6
python bruteforce_check.py

g++ -O2 -std=c++17 -o factor_sampler factor_sampler.cpp
python run_factor_sampler.py         # writes output/factor_sampler_results.md
```

`count_factorizations N a_1 ... a_m` tracks the colours of degrees a_1, ..., a_m; if their sum
is less than N - 1, one more factor, of degree N - 1 - (a_1 + ... + a_m), is the complement of
their union. Leaving the largest factor untracked is usually faster; for the list (1, 2^5) at
N = 12 tracking all the colours is much faster (16 s instead of more than ten minutes), and
`reproduce_exact_tables.py` does so. The program refuses N > 14 and more than 8 tracked colours,
and it stops with a message if a 128-bit integer would overflow.

## Computation times

Measured on a personal computer (Windows, 8 threads for `count_factorizations`):

* `count_factorizations`: every row of Tables 3 and 5 takes less than one minute; the longest
  are (1, 4^3) at N = 14 (55 s), (2^4, 3) at N = 12 (28 s), (2^2, 4^2) at N = 13 (21 s) and
  (1, 2^5) at N = 12 (16 s). In Table 6 the row (1^4, 4, 5) at N = 14 takes about 3 minutes (peak of
  6 million states), the others less than 30 s; the whole of `reproduce_exact_tables.py` takes
  about six minutes. (The list (1^5, 4^2) at N = 14 needs more than 11 GB and was not computed.)
* `one_large_exact.py`: from under a second to about 330 s per row of Table 5; the rows
  (1^6, 7), (1^5, 8) and (1^2, 2^2, 7) at N = 14 exceed 900 s and were obtained with
  `count_factorizations` only.
* `bruteforce_check.py`: about ten seconds.
* `run_factor_sampler.py`: about three minutes in total (times per list are in its output).

## Outputs

* `output/exact_tables.txt`: all exact rows of Tables 3 and 5, recomputed with `count_factorizations`.
* `output/one_large_exact_output.txt`: the rows of Table 5 computed with `one_large_exact.py`.
* `output/bruteforce_check_output.txt`: eight lists with N <= 8, all in agreement.
* `output/factor_sampler_results.md`: the estimates of Table 4 and the comparison lists.

The values of these outputs agree with each other and with the tables of the article.
