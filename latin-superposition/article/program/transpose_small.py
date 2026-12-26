"""What does the column r(A, A^T) of Table 3 of Bereg (arXiv:2311.00992v3) contain? Exact mean over all Latin squares of order 5."""
from itertools import permutations
import math
from fractions import Fraction
n = 5; rows = list(permutations(range(n))); tot = cnt = 0
def rec(sq):
    global tot, cnt
    k = len(sq)
    if k == n:
        cnt += 1; tot += len({(sq[x][y], sq[y][x]) for x in range(n) for y in range(n)}); return
    for r in rows:
        if all(r[c] != s[c] for s in sq for c in range(n)): rec(sq + [r])
# first row fixed: renaming the symbols does not change the number of pairs
rec([rows[0]])
print("squares with first row 01234:", cnt, " exact mean of r(A,A^T):", tot / cnt, Fraction(tot, cnt), " mean number of missing pairs:", n * n - tot / cnt, " Bereg: 11.2769")
table = {5: 11.2769, 6: 15.4191, 7: 20.2193, 8: 25.9692, 9: 32.368, 10: 39.5512, 11: 47.4226, 12: 56.1379, 13: 65.5507, 14: 75.7708, 15: 86.5367, 16: 98.443, 17: 110.387, 18: 123.722, 19: 137.122, 20: 152.056}
print("n, Bereg's value, n^2/e + e^(-3/2) n, difference")
for m, v in table.items(): print(m, v, round(m * m / math.e + math.exp(-1.5) * m, 3), round(v - m * m / math.e - math.exp(-1.5) * m, 3))
