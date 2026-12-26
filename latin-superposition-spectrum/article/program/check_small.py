"""Checks of the constructions of Section 3 on explicit Latin squares. Usage: python check_small.py

A factor is a list F with F[x] = column of the row x. All excesses are computed from the definition.
1. Lemmas 3.3 to 3.5 for random (t, a, x) with {t, a} Hamiltonian and all favourable d, on isotopes of addition tables of
   prime order (all pairs Hamiltonian) and on random squares;
2. the identities behind the counting lemma 3.7 (descents, ascents, favourable orders);
3. the case analysis of Lemma 3.9 on random squares and on addition tables: an odd excess at most 9 on at most 4 symbols.
"""
import random
from collections import Counter
from itertools import combinations
random.seed(7)

def table(n): return [[(x + y) % n for y in range(n)] for x in range(n)]
def shuffled(J):
    n = len(J); r, c, s = (random.sample(range(n), n) for _ in range(3))
    return [[s[J[r[x]][c[y]]] for y in range(n)] for x in range(n)]
def bij(J, a): return [row.index(a) for row in J]
def comp(p, q): return [p[q[x]] for x in range(len(q))]          # p after q
def inv(p):
    q = [0] * len(p)
    for x, y in enumerate(p): q[y] = x
    return q
def cycles(p):
    seen = set(); out = []
    for x in range(len(p)):
        if x not in seen:
            c = [x]; seen.add(x); y = p[x]
            while y != x: c.append(y); seen.add(y); y = p[y]
            out.append(c)
    return out
def ham(J, a, b): return a != b and len(cycles(comp(inv(bij(J, a)), bij(J, b)))) == 1
def symbols(J, F): return [J[x][F[x]] for x in range(len(F))]
def excess(J, Fs):
    n = len(J); S = set()
    for F in Fs: assert sorted(F) == list(range(n)); S |= set(symbols(J, F))
    cells = {(x, F[x]) for F in Fs for x in range(n)}
    assert len(cells) == n * len(Fs) and len(S) == len(Fs)        # a factorization of the cells of the symbols in S
    return sum(len(set(symbols(J, F))) - 1 for F in Fs)
def matching(adj, n):
    col = [-1] * n
    def aug(x, seen):
        for y in adj[x]:
            if y not in seen:
                seen.add(y)
                if col[y] < 0 or aug(col[y], seen): col[y] = x; return True
        return False
    for x in range(n): assert aug(x, set())
    return inv(col)
def complete(J, S, Fs):
    n = len(J); used = {(x, F[x]) for F in Fs for x in range(n)}; Fs = list(Fs)
    while len(Fs) < len(S):
        adj = [[y for y in range(n) if J[x][y] in S and (x, y) not in used] for x in range(n)]
        for a in adj: random.shuffle(a)
        F = matching(adj, n); Fs.append(F); used |= {(x, F[x]) for x in range(n)}
    return Fs
def exchange(N, D, I):
    return [D[x] if x in I else N[x] for x in range(len(N))], [N[x] if x in I else D[x] for x in range(len(N))]
def times(T, cyc):                                               # T composed with the cycle (cyc[0] cyc[1] ...)
    F = list(T)
    for i, x in enumerate(cyc): F[x] = T[cyc[(i + 1) % len(cyc)]]
    return F
def orbit(p, x):
    c = {x}; y = p[x]
    while y != x: c.add(y); y = p[y]
    return c

def test_basic(J, trials):
    """returns the values e0 (with {t,c} Hamiltonian), the values e1, and the number of favourable exchanges"""
    n = len(J); e0s = Counter(); e1s = Counter(); fav = 0
    for _ in range(trials):
        t, a = random.sample(range(n), 2)
        if not ham(J, t, a): continue
        x = random.randrange(n); T, A = bij(J, t), bij(J, a); P = comp(inv(T), A)
        y, z = P[x], P[P[x]]; b, c = J[z][T[x]], J[x][T[z]]
        assert len({t, a, b}) == 3 and len({t, a, c}) == 3
        N1 = times(T, (x, y, z)); assert [J[r][N1[r]] for r in (x, y, z)] == [a, a, b]
        direct = complete(J, {t, a, b}, [N1]); e1 = excess(J, direct); e1s[e1] += 1; assert 4 <= e1 <= 6
        if ham(J, t, c):
            assert b != c and (e1 == 6 or not ham(J, a, b))
            N0 = times(T, (x, z)); first = complete(J, {t, b, c}, [N0]); e0 = excess(J, first); e0s[e0] += 1; assert e0 in (5, 6)
            assert e0 == 6 or not (ham(J, t, b) and ham(J, b, c))
            n1, M = exchange(N0, A, {x, y}); assert n1 == N1; assert excess(J, [n1, M] + first[1:]) == e0 + 2
            for f in range(n):
                if f in (t, a, b, c) or not ham(J, a, f): continue
                F = bij(J, f); I = orbit(comp(inv(M), F), x); assert y not in I; m, g = exchange(M, F, I)
                assert excess(J, [n1, m, g] + first[1:]) == e0 + 4
        for d in range(n):
            if d in (t, a, b) or not ham(J, t, d): continue
            D = bij(J, d); R = comp(inv(T), D); path = [x]
            while R[path[-1]] != x: path.append(R[path[-1]])
            if path.index(y) < path.index(z):
                fav += 1; assert d != c; Q = comp(inv(N1), D)
                for start, gain in ((x, 3), (z, 2)):
                    I = orbit(Q, start); assert len(I & {x, y, z}) == 1
                    p, q = exchange(N1, D, I); assert excess(J, [p, q] + direct[1:]) == e1 + gain
    return dict(e0s), dict(e1s), fav

def random_square(n):
    """random refactorizations of three symbols, rows or columns, from an addition table"""
    J = shuffled(table(n))
    for _ in range(30 * n):
        S = random.sample(range(n), 3); Fs = complete(J, set(S), []); random.shuffle(S)
        for s, F in zip(S, Fs):
            for x in range(n): J[x][F[x]] = s
        J = [[r.index(s) for s in range(n)] for r in J]          # exchange columns and symbols
        J = [list(r) for r in zip(*J)]                           # exchange rows and columns
    return J
for n in (7, 11, 13, 23, 31): print("1. addition table, order", n, test_basic(shuffled(table(n)), 60))
e0, e1, fav = Counter(), Counter(), 0
for n in range(7, 14):
    for _ in range(10):
        r = test_basic(random_square(n), 60); e0 += Counter(r[0]); e1 += Counter(r[1]); fav += r[2]
print("   70 random squares, orders 7 to 13:", dict(e0), dict(e1), fav)

def test_count(J):
    n = len(J)
    for _ in range(40):
        t, a, dt, da = (random.randrange(n) for _ in range(4))
        if t == a or dt == t or da == a: continue
        T, A = bij(J, t), bij(J, a); P2 = comp(comp(inv(T), A), comp(inv(T), A)); P = comp(inv(T), A)
        def rank(S, D):
            R = comp(inv(S), D); r = [0] * n; u = 0
            for i in range(n): r[u] = i; u = R[u]
            return r
        rt, ra = rank(T, bij(J, dt)), rank(A, bij(J, da)); dist = lambda r, u, v: (r[v] - r[u]) % n
        w1 = sum(dist(rt, x, P2[x]) for x in range(n)); w2 = sum(dist(ra, P2[x], x) for x in range(n))
        assert w1 == n * sum(rt[P2[x]] < rt[x] for x in range(n)) and w2 == n * sum(ra[P2[x]] > ra[x] for x in range(n))
        for x in range(n):
            y, z = P[x], P2[x]; good = 0 < dist(rt, x, y) < dist(rt, x, z)
            assert n * good == n + dist(rt, x, z) - dist(rt, x, y) - dist(rt, y, z)
for n in (11, 13, 31): test_count(shuffled(table(n)))
print("2. descents and favourable orders: ok")

def odd(J):
    """an odd excess at most 9 found by the case analysis of Lemma 3.9; None if all pairs are Hamiltonian"""
    n = len(J); B = [bij(J, a) for a in range(n)]; I = [inv(p) for p in B]
    for tri in combinations(range(n), 3):                        # a disconnected triple gives 3
        t, a, b = tri; p, q = comp(I[t], B[a]), comp(I[t], B[b]); seen = {0}; todo = [0]
        while todo:
            u = todo.pop()
            for v in (p[u], q[u], I[a][B[t][u]], I[b][B[t][u]]):
                if v not in seen: seen.add(v); todo.append(v)
        if len(seen) < n:
            Fs = [[B[s2][x] if x in seen else B[s1][x] for x in range(n)] for s1, s2 in ((t, a), (a, b), (b, t))]
            e = excess(J, Fs); assert e == 3; return e
    best = None
    for t in range(n):
        for d in range(n):
            if d != t:
                for c in cycles(comp(I[t], B[d])):
                    if len(c) >= 3 and (best is None or len(c) < len(best[2])): best = (t, d, c)
    t, d, c = best
    if len(c) == n: return None
    T, D, V = B[t], B[d], set(c)
    for x in c:
        for y in c:
            if x == y: continue
            a = J[x][T[y]]
            if a == d: continue
            P = comp(I[t], B[a]); z = P[y]
            if z == x:
                N = times(T, (x, y)); Fs = complete(J, {t, a}, [N]); assert excess(J, Fs) == 2
            elif z not in V:
                N = times(T, (x, y, z)); b = J[z][T[x]]; assert b not in (t, d); Fs = complete(J, {t, a, b}, [N])
                e = excess(J, Fs)
                if e % 2: assert e <= 5; return e
            else: continue
            e = excess(J, Fs); p, q = exchange(N, D, orbit(comp(inv(N), D), x)); e2 = excess(J, [p, q] + Fs[1:])
            assert e2 == e + 3 and e2 <= 9; return e2
    raise AssertionError
print("3. random squares:", Counter(odd(random_square(n)) for n in (9, 10, 11, 12, 13, 14, 17, 20) for _ in range(6)))
print("   tables:", {n: odd(shuffled(table(n))) for n in (9, 11, 12, 15, 16, 25)})
