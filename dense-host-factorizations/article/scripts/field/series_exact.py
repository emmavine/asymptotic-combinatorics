# Exact values of Phi on symmetric hosts, against the series of field_series.py.
import itertools, math
import numpy as np
from field_series import predict

def h_complete(N, w, c):
    h = [1.0, c]
    for s in range(2, N + 1): h.append(c * h[s - 1] + w * (s - 1) * h[s - 2])
    return h

def exact_complete(N, k, y):
    w = k * (1 / (N - 1) - 1 / N)
    perms = list(itertools.permutations(range(k)))
    # non-adjacent pairs do not occur (the diagonal is excluded from matchings)
    H = [[h_complete(N, w, y[i, j]) for j in range(k)] for i in range(k)]
    fact = [math.factorial(i) for i in range(N + 1)]
    per = sum(math.prod(y[i, s[i]] for i in range(k)) for s in perms)
    total = []
    def rec(t, left, cnt):
        if t == len(perms) - 1:
            cnt = cnt + [left]; size = [[0] * k for _ in range(k)]; mult = fact[N]
            for s, m in zip(perms, cnt):
                mult //= fact[m]
                for i in range(k): size[i][s[i]] += m
            val = mult / per ** N
            for i in range(k):
                for j in range(k): val *= H[i][j][size[i][j]]
            total.append(val); return
        for m in range(left + 1): rec(t + 1, left - m, cnt + [m])
    rec(0, N, [])
    return math.fsum(total)

def exact_multipartite(r, m, y):
    """complete r-partite host (r = 3), k = 2."""
    assert r == 3
    N = r * m; g = N - m; k = 2
    win, wout = k * (-1 / N), k * (1 / g - 1 / N)
    def table(c):
        h = np.zeros((m + 1, m + 1, m + 1))
        for a in range(m + 1):
            for b in range(m + 1):
                for d in range(m + 1):
                    s = [a, b, d]
                    if a + b + d == 0: h[a, b, d] = 1.0; continue
                    i = next(t for t in range(3) if s[t])
                    s[i] -= 1
                    v = c * h[tuple(s)]
                    for j in range(3):
                        if s[j]:
                            z = s.copy(); z[j] -= 1
                            v += (win if i == j else wout) * s[j] * h[tuple(z)]
                    h[a, b, d] = v
        return h
    H = [[table(y[i, j]) for j in range(2)] for i in range(2)]
    per = y[0, 0] * y[1, 1] + y[0, 1] * y[1, 0]
    f = slice(None, None, -1)
    B = np.array([math.comb(m, a) for a in range(m + 1)], float)
    val = (H[0][0] * H[1][1] / per ** N) * (H[0][1] * H[1][0])[f, f, f]
    return float(np.einsum('abc,a,b,c->', val, B, B, B))

def Rmat(N, g, adj):
    return np.array([[(1 / g if adj(u, v) else 0) - 1 / N for v in range(N)] for u in range(N)])

rng = np.random.default_rng(1)
Y = {1: np.ones((3, 3)), 2: 1 + 0.3 * rng.uniform(-1, 1, (3, 3))}
print("complete graph, k=3  (N, log exact - lead, log series - lead, N^2 * error)")
for tag, y in Y.items():
    for N in (12, 18, 24, 36, 48):
        R = Rmat(N, N - 1, lambda u, v: u != v)
        d = predict(R, 3, y); lead = 3 / (2 * (N - 1) / N)
        ex = math.log(exact_complete(N, 3, y)); 
        print(f"y{tag} N={N}: {ex-lead:+.5f} {d['total']-lead:+.5f}  N2err={N*N*(ex-d['total']):+.3f}")
print("complete tripartite, k=2")
Y2 = {1: np.ones((2, 2)), 2: np.array([[1.3, 0.8], [0.9, 1.15]])}
for tag, y in Y2.items():
    for m in (6, 10, 20, 40, 60):
        N = 3 * m; R = Rmat(N, 2 * m, lambda u, v: u // m != v // m)
        d = predict(R, 2, y); ex = math.log(exact_multipartite(3, m, y))
        print(f"y{tag} N={N}: exact {ex:+.5f} series {d['total']:+.5f} N2err={N*N*(ex-d['total']):+.3f} "
              f"(ring {d['ring']:+.4f} fig8 {d['fig8']:+.4f} theta {d['theta']:+.4f} dumb {d['dumb']:+.1e})")
