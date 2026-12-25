"""Summary statistics of the output of simulate. usage: python summarize.py N file"""
import math, sys

def moments(v):
    n = len(v); m = sum(v) / n
    c2, c3, c4 = (sum((x - m) ** k for x in v) / n for k in (2, 3, 4))
    return m, c2, (c3 / c2 ** 1.5 if c2 else 0), (c4 / c2 ** 2 - 3 if c2 else 0)

N = int(sys.argv[1])
rows = [list(map(int, l.split())) for l in open(sys.argv[2])]
rows = [r for r in rows if len(r) == 7]
n = len(rows)
col = lambda i: [r[i] for r in rows]
X, C6, H, S = (moments(col(i)) for i in (0, 1, 3, 4))
print(f'N={N} samples={n}')
print(f'  X   mean {X[0]:.3f} +- {math.sqrt(X[1]/n):.3f}  N(N-1)/8 = {N*(N-1)/8}  var/(N^2/8) = {X[1]/(N*N/8):.3f}'
      f'  skewness {X[2]:.2f}  excess kurtosis {X[3]:.2f}')
if C6[1]:
    cov = sum((r[0] - X[0]) * (r[1] - C6[0]) for r in rows) / n
    print(f'  six-cycles  mean/(N^2/12) = {C6[0]/(N*N/12):.3f}  var/(N^2/12) = {C6[1]/(N*N/12):.3f}'
          f'  correlation with X = {cov/math.sqrt(X[1]*C6[1]):+.3f}')
print(f'  Hamiltonian pairs  mean {H[0]:.3f}  var/mean = {H[1]/H[0]:.3f}  1 - share of Hamiltonian pairs = {1-H[0]/((N-1)*(N-2)/2):.3f}')
print(f'  sub-one-factorizations of order 4  mean {S[0]:.4f}  N/24 = {N/24:.4f}  var/mean = {S[1]/S[0] if S[0] else 0:.3f}')
mx = col(5)
if N == 8:
    xs = col(0)
    print('  frequencies of X, times 6240:', {k: round(6240 * xs.count(k) / n, 1) for k in sorted(set(xs))})
    exact = {0: 960, 6: 1680, 14: 2520, 18: 420, 26: 630, 42: 30}
    print('  exact numbers:               ', exact)
    chi2 = sum((xs.count(k) - n * v / 6240) ** 2 / (n * v / 6240) for k, v in exact.items())
    print(f'  chi-square statistic (5 degrees of freedom): {chi2:.2f}')
print('  largest X_ik:', {k: round(mx.count(k) / n, 4) for k in sorted(set(mx))})
