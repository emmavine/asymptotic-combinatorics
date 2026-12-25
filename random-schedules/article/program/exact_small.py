"""Exact distributions over all unordered 1-factorizations of K_N, N=4,6,8.
X = number of two-coloured 4-cycles, H = number of Hamiltonian pairs,
S = number of sub-1-factorizations of order 4, C6 = two-coloured 6-cycles."""
import sys, itertools
from collections import Counter
from fractions import Fraction

def matchings(vs):
    if not vs:
        yield ()
        return
    a = vs[0]
    for i in range(1, len(vs)):
        for r in matchings(vs[1:i] + vs[i+1:]):
            yield ((a, vs[i]),) + r

def cyc(m1, m2, N):
    seen = [False]*N; out = []
    for v in range(N):
        if not seen[v]:
            L = 0; x = v
            while not seen[x]:
                seen[x] = True; y = m1[x]; seen[y] = True; x = m2[y]; L += 2
            out.append(L)
    return tuple(sorted(out))

def run(N):
    ms = list(matchings(list(range(N))))
    idx = {}
    for i in range(N):
        for j in range(i+1, N): idx[(i, j)] = len(idx)
    by = {k: [] for k in range(1, N)}
    for m in ms:
        mask = 0; arr = [0]*N
        for a, b in m:
            mask |= 1 << idx[(a, b)]; arr[a] = b; arr[b] = a
        by[arr[0]].append((mask, tuple(arr)))
    cache = {}
    res = Counter(); 
    def rec(k, used, chosen, types):
        if k == N:
            X = sum(t.count(4) for t in types); C6 = sum(t.count(6) for t in types)
            H = sum(1 for t in types if len(t) == 1)
            # sub-factorizations of order 4: vertex sets {0..} closed under 3 colours
            S = 0
            for a, b, c, d in itertools.combinations(range(N), 4):
                ok = True
                for (p, q, r, s) in ((a, b, c, d), (a, c, b, d), (a, d, b, c)):
                    if not any(m[p] == q and m[r] == s for m in chosen): ok = False; break
                S += ok
            res[(X, H, S, C6)] += 1
            return
        for mask, arr in by[k]:
            if used & mask: continue
            tt = []
            for m in chosen:
                key = (m, arr)
                if key not in cache: cache[key] = cyc(m, arr, N)
                tt.append(cache[key])
            rec(k+1, used | mask, chosen + [arr], types + tt)
    rec(1, 0, [], [])
    return res

if __name__ == '__main__':
    for N in map(int, sys.argv[1:] or ['4', '6', '8']):
        r = run(N); tot = sum(r.values())
        print('N', N, 'total', tot)
        for name, i in (('X', 0), ('H', 1), ('S', 2), ('C6', 3)):
            c = Counter()
            for k, v in r.items(): c[k[i]] += v
            m = Fraction(sum(k*v for k, v in c.items()), tot)
            var = Fraction(sum(k*k*v for k, v in c.items()), tot) - m*m
            print(' ', name, dict(sorted(c.items())), 'mean', m, float(m), 'var', float(var))
        print('  reference N(N-1)/8 =', N*(N-1)/8, ' N^2/8 =', N*N/8, ' N/24 =', N/24)
