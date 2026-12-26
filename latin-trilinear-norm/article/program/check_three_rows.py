"""Exact checks (integers and fractions only) for the pattern of Theorem F (three rows).
Usage: python check_three_rows.py"""
from fractions import Fraction as Q
from itertools import combinations
from math import comb

# The partial Latin square P: three rows, columns 1..6, symbols 1..6, fourteen entries.
P = [{1: 4, 2: 2, 3: 3, 4: 1}, {1: 2, 2: 3, 3: 1, 4: 5, 5: 4}, {1: 3, 2: 1, 3: 2, 4: 6, 6: 4}]
E = [(r, c, s) for r, row in enumerate(P) for c, s in row.items()]
assert len(E) == 14
for i, j in ((0, 1), (0, 2), (1, 2)):
    assert len({(e[i], e[j]) for e in E}) == 14          # partial Latin square
u = {1: 30, 2: 36, 3: 36, 4: 14, 5: 5, 6: 5}             # weights of the columns, and of the symbols
form = sum(u[c] * u[s] for _, c, s in E)
norm = sum(v * v for v in u.values())
print("form", form, " squared norms", norm, " quotient", Q(form, norm), "=", float(Q(form, norm)))
assert Q(form, norm) > Q(2842, 1000) and Q(2842, 1000) ** 2 > 8
worst = Q(0)
for m in range(1, 1 << 14):                              # all nonempty subsets
    S = [E[k] for k in range(14) if m >> k & 1]
    lines = len({r for r, _, _ in S}) + len({c for _, c, _ in S}) + len({s for _, _, s in S})
    worst = max(worst, Q(len(S), lines))
print("max |P'|/v(P') over the nonempty subsets:", worst)
assert worst < 1
print("ok")
