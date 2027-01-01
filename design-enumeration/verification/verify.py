"""Checks for "The number of simple designs of polynomial index".

python verify.py      (standard library only, well under one minute)

1. lattice index and determinant of the incidence matrix in small cases;
2. the 15 diagrams of second order: numbers of pairings and leading sums,
   the latter evaluated from all configurations of triples;
3. exact numbers of simple 2-(n,3,lambda) designs against the formula;
4. exact numbers of regular graphs against the case (t,q)=(1,2).
"""
from collections import Counter, defaultdict
from fractions import Fraction as Q
from functools import lru_cache
from itertools import combinations, permutations
from math import comb, exp, factorial as fac, log, pi, prod

# ---------------------------------------------------------------- 1. lattice
def h(n, i): return comb(n, i) - (comb(n, i - 1) if i else 0)

def det(m):
    m = [[Q(x) for x in r] for r in m]; d = Q(1); k = len(m)
    for i in range(k):
        p = next((r for r in range(i, k) if m[r][i]), None)
        if p is None: return Q(0)
        if p != i: m[i], m[p] = m[p], m[i]; d = -d
        d *= m[i][i]
        for r in range(i + 1, k):
            f = m[r][i] / m[i][i]
            if f: m[r] = [x - f * y for x, y in zip(m[r], m[i])]
    return d

def standard(n, i): return [s for s in combinations(range(1, n + 1), i)
                            if all(x >= 2 * (j + 1) for j, x in enumerate(s))]

def check_lattice(n, t, q):
    T = [set(a) for a in combinations(range(1, n + 1), t)]
    B = [set(a) for a in combinations(range(1, n + 1), q)]
    S = [set(s) for i in range(t + 1) for s in standard(n, i)]
    assert len(S) == len(T)
    assert abs(det([[int(s <= a) for s in S] for a in T])) == 1
    gram = det([[sum(a <= x and c <= x for x in B) for c in T] for a in T])
    assert gram == prod((comb(q - i, t - i) * comb(n - t - i, q - t)) ** h(n, i) for i in range(t + 1))

for case in [(5, 1, 2), (6, 1, 3), (6, 2, 3), (7, 2, 3), (8, 2, 4)]: check_lattice(*case)
print("1. basis and determinant correct for (n,t,q) = (5,1,2),(6,1,3),(6,2,3),(7,2,3),(8,2,4)")

# --------------------------------------------------------------- 2. diagrams
def multigraphs(deg):
    k = len(deg); E = [(i, j) for i in range(k) for j in range(i, k)]
    def rec(e, d):
        if e == len(E):
            if not any(d): yield ()
            return
        i, j = E[e]
        for m in range((d[i] // 2 if i == j else min(d[i], d[j])) + 1):
            f = list(d); f[i] -= m; f[j] -= m
            for r in rec(e + 1, f): yield (((i, j), m),) * (m > 0) + r
    yield from rec(0, list(deg))

def reach(k, edges):
    s = {0}
    for _ in range(k):
        for a, b in edges:
            if a in s or b in s: s |= {a, b}
    return len(s) == k

def classes(deg):
    c = Counter()
    for g in multigraphs(deg):
        if reach(len(deg), [e for e, _ in g]):
            w = prod(map(fac, deg))
            for (a, b), m in g: w //= fac(m) * (2 ** m if a == b else 1)
            c[min(tuple(sorted((tuple(sorted((p[a], p[b]))), m) for (a, b), m in g))
                  for p in permutations(range(len(deg)))
                  if all(deg[x] == y for x, y in zip(p, deg)))] += w
    return c

def configurations(k):
    a = [((), 0, Q(1))]
    for _ in range(k):
        a = [(bl + (frozenset(u + tuple(range(v, v + 3 - j))),), v + 3 - j, x / fac(3 - j))
             for bl, v, x in a for j in range(4) for u in combinations(range(v), j)]
    return a

GAMMA, BETA = (6, -2, 1, 3), (3, 2, 1, 1)    # projector entries ~ GAMMA n^-BETA
CONF = {k: configurations(k) for k in range(1, 5)}
def leading(deg, g):
    out = Q(0)
    for bl, v, x in CONF[len(deg)]:
        js = [(len(bl[a] & bl[b]), m) for (a, b), m in g]
        cost = sum(BETA[j] * m for j, m in js)
        assert cost >= v
        if cost == v: out += x * prod(GAMMA[j] ** m for j, m in js)
    return out

print("2. diagrams: profile, edges with multiplicities, pairings, leading sum")
CUM = {3: lambda v: 1, 4: lambda v: 1 - 6 * v, 5: lambda v: 1 - 12 * v, 6: lambda v: 1 - 30 * v + 120 * v * v}
TR = {}
for deg in [(6,), (3, 5), (4, 4), (3, 3, 4), (3, 3, 3, 3)]:
    s = Q(0)
    for g, w in sorted(classes(deg).items()):
        V = leading(deg, g); s += w * V
        print("  ", deg, " ".join(f"{a+1}{b+1}^{m}" for (a, b), m in g), w, V)
    TR[deg] = (-1) ** (sum(deg) // 2) * s / prod(map(fac, deg)) / prod(map(fac, Counter(deg).values()))
    print("   total", s, " with factorials and sign", TR[deg])
def second(v):
    return sum(T * prod(CUM[r](v) for r in deg) * (1 - 4 * v) ** (sum(r % 2 for r in deg) // 2)
               for deg, T in TR.items()) / v ** 2
for v in (Q(1, 4), Q(1, 5), Q(1, 7), Q(2, 9)): assert second(v) == 1 / (12 * v) - Q(2, 3)
print("   limit of the second correction = 1/(12v) - 2/3: confirmed")

# -------------------------------------------------- 3. triples, exact numbers
@lru_cache(None)
def count(k, w):
    """simple 3-graphs on k points with pair multiplicities w (upper triangle)."""
    W = [[0] * k for _ in range(k)]
    for (i, j), x in zip(combinations(range(k), 2), w): W[i][j] = W[j][i] = x
    if any(x > k - 2 for x in w): return 0
    if any(sum(r) % 2 for r in W) or sum(w) % 3: return 0
    if k == 3: return int(w[0] == w[1] == w[2])
    o = sorted(range(k), key=lambda i: (sum(W[i]), sorted(W[i]), sorted((sorted(W[j]), W[i][j]) for j in range(k))))
    W = [[W[i][j] for j in o] for i in o]
    total = 0
    def row(i, d):                       # the link of the last point: degrees W[k-1]
        nonlocal total
        while i < k - 1 and d[i] == 0: i += 1
        if i == k - 1:
            total += canon(k - 1, tuple(W[a][b] for a, b in combinations(range(k - 1), 2))); return
        for c in combinations([x for x in range(i + 1, k - 1) if d[x] and W[i][x]], d[i]):
            e = list(d); e[i] = 0
            for x in c: e[x] -= 1; W[i][x] -= 1; W[x][i] -= 1
            row(i + 1, e)
            for x in c: W[i][x] += 1; W[x][i] += 1
    row(0, W[k - 1][:k - 1])
    return total

def canon(k, w):
    W = [[0] * k for _ in range(k)]
    for (i, j), x in zip(combinations(range(k), 2), w): W[i][j] = W[j][i] = x
    c = [0] * k
    for _ in range(3):
        s = [(c[i], tuple(sorted((W[i][j], c[j]) for j in range(k) if j != i))) for i in range(k)]
        r = {x: y for y, x in enumerate(sorted(set(s)))}; c = [r[x] for x in s]
    o = sorted(range(k), key=lambda i: c[i])
    return count(k, tuple(W[o[i]][o[j]] for i, j in combinations(range(k), 2)))

def gauss(n, l):
    p = l / (n - 2); v = p * (1 - p); N = comb(n, 2)
    return (log(3) + (n - 1) * log(2) + comb(n, 3) * (-p * log(p) - (1 - p) * log(1 - p)) - N / 2 * log(2 * pi * v)
            - .5 * (log(3 * (n - 2)) + (n - 1) * log(2 * (n - 3)) + (N - n) * log(n - 4))), v

# computed with count.cpp, (11,3) with count_parts.cpp; the other entries of the table are recomputed here
STORED = {(9, 3): 108001320, (10, 2): 1301946240,
          (10, 4): 21795478264980, (11, 3): 280957383636955200, (12, 2): 42441661637458650}
print("3. n lambda p  exact  formula  ratio  without corrections  n^2/lambda^3")
for n, l in [(6, 2), (7, 1), (7, 2), (9, 1), (9, 2), (9, 3), (10, 2), (10, 4), (11, 3), (12, 2)]:
    D = STORED.get((n, l)) or canon(n, (l,) * comb(n, 2))
    g, v = gauss(n, l); f = g - ((5 + 1 / v) * n + 13 + 1 / v) / 24
    print(f"   {n:2d} {l} {l/(n-2):.3f} {D:>20d} {exp(f):.4e} {D/exp(f):.4f} {exp(log(D)-g):.5f} {n*n/l**3:.2f}")

# ------------------------------------------------------------ 4. graphs (1,2)
def regular(n, k):
    @lru_cache(None)
    def f(d):
        if not d: return 1
        if d[-1] >= len(d): return 0
        x, rest = d[-1], d[:-1]; c = Counter(rest); ks = sorted(c); out = 0
        def rec(i, left, new, ways):
            nonlocal out
            if i == len(ks):
                if left == 0: out += ways * f(tuple(sorted(new)))
                return
            for j in range(min(left, c[ks[i]]) + 1):
                if j and ks[i] == 0: break
                rec(i + 1, left - j, new + [ks[i] - 1] * j + [ks[i]] * (c[ks[i]] - j), ways * comb(c[ks[i]], j))
        rec(0, x, [], 1); return out
    return f((k,) * n)
print("4. regular graphs of degree k on n points: exact/formula and n*log(ratio)")
for n in (8, 12, 16):
    k = n // 2 - 1; p = k / (n - 1); v = p * (1 - p); H = -p * log(p) - (1 - p) * log(1 - p)
    # K/sqrt(det) (2 pi v)^(-n/2) exp(MH + gamma_1), gamma_1 exact in n
    P0 = Q(2, n - 1); P1 = (1 - P0) / (n - 2); P2 = -2 * P1 / (n - 3); M = comb(n, 2)
    cube = M * (P0 ** 3 + 2 * (n - 2) * P1 ** 3 + comb(n - 2, 2) * P2 ** 3)
    f = (log(2) - .5 * (log(2 * (n - 1)) + (n - 1) * log(n - 2)) - n / 2 * log(2 * pi * v) + M * H
         - M * float(P0) ** 2 / 4 - (1 - 4 * v) / (12 * v) * float(cube))
    r = log(regular(n, k)) - f
    print(f"   {n:2d} {k} {exp(r):.4f} {n*r:.3f}")
