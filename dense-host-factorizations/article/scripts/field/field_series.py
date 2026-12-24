# First-order (1/N) Wick expansion of log( Phi(kR,y) / per(y)^N ), compared with exact values.
# Diagrams: rings (full determinant), figure-eight, theta, dumbbell. R = A/g - J/N.
import itertools, math, sys
import numpy as np

def per_data(k, y):
    perms = list(itertools.permutations(range(k)))
    w = [math.prod(y[i, s[i]] for i in range(k)) for s in perms]
    Z = sum(w)
    cells = [(i, j) for i in range(k) for j in range(k)]
    idx = {c: a for a, c in enumerate(cells)}
    sets = [frozenset(idx[(i, s[i])] for i in range(k)) for s in perms]
    def M(block):                      # d^block per / per ; zero on repeated cells
        D = set(block)
        if len(D) < len(block): return 0.0
        t = 0.0
        for s, ws in zip(sets, w):
            if D <= s: t += ws / math.prod(y[cells[a]] for a in D)
        return t / Z
    return len(cells), Z, M

def partitions(n):
    if n == 0: yield []; return
    for p in partitions(n - 1):
        for i in range(len(p)): yield p[:i] + [p[i] + [n - 1]] + p[i + 1:]
        yield p + [[n - 1]]

def tensor(M, K, n):
    parts = list(partitions(n)); T = np.zeros((K,) * n); cache = {}
    for a in itertools.product(range(K), repeat=n):
        key = tuple(sorted(a))
        if key not in cache:
            cache[key] = sum((-1) ** (len(p) - 1) * math.factorial(len(p) - 1) *
                             math.prod(M([key[i] for i in b]) for b in p) for p in parts)
        T[a] = cache[key]
    return T

def predict(R, k, y):
    K, Z, M = per_data(k, y)
    V, k3, k4 = tensor(M, K, 2), tensor(M, K, 3), tensor(M, K, 4)
    mu, E = np.linalg.eigh(V); lam, Q = np.linalg.eigh(R)
    ring = sum(-0.5 * math.log(1 - k * l * m) for l in lam for m in mu)
    P = [(Q * (k * lam / (1 - k * m * lam))) @ Q.T for m in mu]        # dressed propagator per mode
    T3 = np.einsum('abc,ar,bs,ct->rst', k3, E, E, E)
    T4 = np.einsum('abcd,ar,bs,ct,du->rstu', k4, E, E, E, E)
    D = np.array([np.diag(p) for p in P])                              # D[r,v] = P_r(v,v)
    fig8 = np.einsum('rrss,rv,sv->', T4, D, D) / 8
    tad = np.einsum('rrs,rv->sv', T3, D)
    dumb = sum(tad[s] @ P[s] @ tad[s] for s in range(K)) / 8
    theta = 0.0
    for r, s, t in itertools.product(range(K), repeat=3):
        if abs(T3[r, s, t]) > 1e-12: theta += T3[r, s, t] ** 2 * np.sum(P[r] * P[s] * P[t])
    theta /= 12
    q = None
    return dict(Z=Z, ring=ring, fig8=fig8, theta=theta, dumb=dumb, total=ring + fig8 + theta + dumb,
                trV=np.trace(V))

def limit_coeff(p, k=3):
    """N * (log ratio) as N -> infinity for a random-like host of density p, y = 1."""
    y = np.ones((k, k)); K, Z, M = per_data(k, y)
    V, k3, k4 = tensor(M, K, 2), tensor(M, K, 3), tensor(M, K, 4)
    mu, E = np.linalg.eigh(V); q = (1 - p) / p
    trR3 = -(1 - p) * (2 - p) / p ** 2  # placeholder, measured below on the graphs
    C = k * (-np.eye(K) + k * q * V)                                   # N * self-propagator
    fig8 = np.einsum('abcd,ab,cd->', k4, C, C) / 8
    sR3 = (1 - p) * (1 - 2 * p) / p ** 2                               # N * sum_{uv} R_uv^3
    theta = k ** 3 * sR3 * np.sum(k3 ** 2) / 12
    ring4 = k ** 4 * (2 * q * q) * np.sum(mu ** 4) / 8                 # N tr R^4 -> 2 q^2
    r3unit = k ** 3 * np.sum(mu ** 3) / 6                              # times N tr R^3
    return fig8, theta, ring4, r3unit

def graph(path):
    with open(path) as f:
        N, g = map(int, f.readline().split()); A = np.zeros((N, N))
        for l in f:
            u, v = map(int, l.split()); A[u, v] = A[v, u] = 1
    return N, g, A / g - np.ones((N, N)) / N
