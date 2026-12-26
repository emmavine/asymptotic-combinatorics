"""Exact checks in rational arithmetic, by enumeration, for the identities of the paper. Usage: python check_exact.py

1. mean of R, and E (m)_k = 1, over all permutations of rows and columns (orders 3 and 4);
2. the expansion of the factorial sums (Lemma 3.1) for k = 2, 3, order 4;
3. the values of the two special configurations of Section 4, for groups of order 4 and 5 and a square of order 5;
4. the classification (Lemma 4.2): all connected configurations with 2 to 4 lists and at most 8 positions."""
from fractions import Fraction as Q
from itertools import permutations, product, combinations
from math import comb, factorial

def falling(a, k):
    r = 1
    for i in range(k): r *= a - i
    return r
cyc = lambda n: [[(a + b) % n for b in range(n)] for a in range(n)]
v4 = [[a ^ b for b in range(4)] for a in range(4)]
b5 = [list(map(int, r)) for r in ("01234", "10342", "23401", "34120", "42013")]
inter = lambda L: sum(L[a][c] == L[b][d] and L[a][d] == L[b][c] for a, b in combinations(range(len(L)), 2) for c, d in combinations(range(len(L)), 2))

def mult(J, K, U, V):
    n = len(J); m = [[0] * n for _ in range(n)]
    for x in range(n):
        for y in range(n): m[J[x][y]][K[U[x]][V[y]]] += 1
    return [c for r in m for c in r]

for J, K in ((cyc(3), cyc(3)), (cyc(4), v4), (v4, v4)):
    n = len(J); P = list(permutations(range(n))); tot = 0; fk = [0] * (n + 1)
    for U in P:
        for V in P:
            m = mult(J, K, U, V); tot += sum(c > 0 for c in m)
            for k in range(n + 1): fk[k] += sum(falling(c, k) for c in m)
    N = len(P) ** 2
    assert Q(tot, N) == n * n * (1 - sum(Q((-1) ** t, factorial(t)) for t in range(n + 1)))
    assert all(Q(f, N) == n * n for f in fk)
print("1. means: ok")

def lists(n, k):
    for xs in permutations(range(n), k):
        for ys in permutations(range(n), k): yield list(zip(xs, ys))
def A(L, cells):
    n = len(L); s = Q(0)
    for a in range(n):
        p = Q(1)
        for x, y in cells: p *= (L[x][y] == a) - Q(1, n)
        s += p
    return s
import random
random.seed(1)
for J, K in ((cyc(4), v4), (v4, v4)):
    n = 4
    for k in (2, 3):
        for _ in range(2):
            U, V = random.sample(range(n), n), random.sample(range(n), n)
            left = sum(falling(c, k) for c in mult(J, K, U, V)); right = Q(0)
            subsets = [S for r in range(k + 1) for S in combinations(range(k), r)]
            for S in subsets:
                for T in subsets:
                    D = sorted(set(S) | set(T)); d = len(D); q = len(set(S) ^ set(T))
                    y = sum(A(J, [e[D.index(i)] for i in S]) * A(K, [(U[e[D.index(i)][0]], V[e[D.index(i)][1]]) for i in T]) for e in lists(n, d))
                    right += Q(falling(n - d, k - d) ** 2, n ** (2 * (k - d))) * y / n ** q
            assert left == right
print("2. expansion of the factorial sums: ok")

for L in (cyc(4), v4, cyc(5), b5):
    n = len(L); h = [[[(L[x][y] == a) - Q(1, n) for y in range(n)] for x in range(n)] for a in range(n)]
    cells = list(product(range(n), repeat=2))
    for k in (2, 3):
        s = sum(sum(h[a][x][y] * h[b][x][y] for x, y in cells) ** k for a in range(n) for b in range(n))
        assert s == n * (n - 1) ** k + n * (n - 1) * (-1) ** k
    g = lambda p, q: (L[p[0]][p[1]] == L[q[0]][q[1]]) - Q(1, n)
    s = sum(g((x, y), (z, t)) * g((x, t), (z, y)) for x in range(n) for z in range(n) for y in range(n) for t in range(n))
    assert s == 4 * inter(L)
print("3. special configurations: ok; intercalates", [inter(L) for L in (cyc(4), v4, cyc(5), b5)])

# 4. classification. An edge is (row, column, list). Only edges matter; every vertex has degree >= 2.
def best(edges):
    """largest number of one-vertex steps in a complete exploration (depth-first search)"""
    E = [frozenset((("r", a), ("c", b), ("l", c))) for a, b, c in edges]; allv = frozenset().union(*E); memo = {}
    def go(V):
        if V == allv: return 0
        if V in memo: return memo[V]
        r = -99
        for e in E:
            new = len(e - V)
            if new in (1, 2) : r = max(r, (new == 1) + go(V | e))
        memo[V] = r; return r
    return max(go(e) for e in E)
def special(edges):
    ls = sorted({c for _, _, c in edges})
    if len(ls) != 2: return False
    s, t = ({(a, b) for a, b, c in edges if c == l} for l in ls)
    if s == t: return True
    if len(s) == len(t) == 2:
        (a, b), (c, d) = sorted(s); return t == {(a, d), (c, b)}
    return False
def canon_matchings(rows, cols, size):
    for rs in combinations(range(rows), size):
        for cs in permutations(range(cols), size): yield tuple(zip(rs, cs))
count = bad = spec = 0
for r in (2, 3, 4):
    for sizes in product((2, 3, 4), repeat=r):
        P = sum(sizes)
        if P > 8 or list(sizes) != sorted(sizes, reverse=True): continue
        lim = P // 2
        # first list fixed on the diagonal, up to renaming rows and columns
        first = tuple((i, i) for i in range(sizes[0]))
        pools = [list(canon_matchings(lim, lim, s)) for s in sizes[1:]]
        for rest in product(*pools):
            edges = [(a, b, 0) for a, b in first] + [(a, b, i + 1) for i, M in enumerate(rest) for a, b in M]
            dr = {}; dc = {}
            for a, b, _ in edges: dr[a] = dr.get(a, 0) + 1; dc[b] = dc.get(b, 0) + 1
            if min(dr.values()) < 2 or min(dc.values()) < 2: continue
            j = best(edges)
            if j < 0: continue                      # not connected
            count += 1; sp = special(edges); spec += sp
            assert j >= 1
            if (j == 1) != sp: bad += 1
print("4. classification:", count, "connected configurations,", spec, "special, exceptions:", bad)
assert bad == 0
