# Objectif : hotes, constantes de la formule explicite (Theoreme A (iii) de l'article), appel de sis_count.exe. Date : 2026-12-24.
# gamma et la prevision sont calcules en virgule flottante double (numpy.linalg.eigvalsh) ; les comptes exacts sont entiers.
import math, random, subprocess, os, time
import numpy as np
HERE = os.path.dirname(os.path.abspath(__file__))
EXE = os.path.join(HERE, "sis_count.exe")

def from_edges(N, E):
    A = [set() for _ in range(N)]
    for u, v in E:
        assert u != v
        A[u].add(v); A[v].add(u)
    return A

def complete(N): return [set(range(N)) - {v} for v in range(N)]
def complement(A): return [set(range(len(A))) - A[v] - {v} for v in range(len(A))]

def circulant(N, S):
    return [{(v + s) % N for s in S} | {(v - s) % N for s in S} for v in range(N)]

def switch(A, rng, steps, keep=lambda a, b, c, d: True):
    """Chaine d'echanges ab,cd -> ad,cb (preserve les degres)."""
    A = [set(x) for x in A]
    N = len(A)
    for _ in range(steps):
        a = rng.randrange(N); c = rng.randrange(N)
        b = rng.choice(sorted(A[a])); d = rng.choice(sorted(A[c]))
        if len({a, b, c, d}) < 4 or d in A[a] or b in A[c] or not keep(a, b, c, d):
            continue
        A[a].remove(b); A[b].remove(a); A[c].remove(d); A[d].remove(c)
        A[a].add(d); A[d].add(a); A[c].add(b); A[b].add(c)
    return A

def random_regular(N, g, seed):
    rng = random.Random(1000 * N + 10 * g + seed)
    S = []
    k = 1
    while 2 * len(S) + 2 <= g:
        S.append(k); k += 1
    if g % 2: S.append(N // 2)
    return switch(circulant(N, S), rng, 60 * N * g)

def random_circulant(N, g, seed):
    rng = random.Random(77000 + 1000 * N + 10 * g + seed)
    S = rng.sample(range(1, N // 2), g // 2) + ([N // 2] if g % 2 else [])
    return circulant(N, S)

def paley_double(q):
    """Paley(q)[K2] : N=2q, degre q, valeurs propres +-sqrt(q), -1. q premier =1 mod 4, ou q=9."""
    if q == 9:   # Paley(9) = K3 x K3 (graphe des tours)
        adj = lambda i, j: i != j and (i // 3 == j // 3 or i % 3 == j % 3)
    else:
        sq = {x * x % q for x in range(1, q)}
        adj = lambda i, j: (i - j) % q in sq
    return [{w for w in range(2 * q) if w != v and (w // 2 == v // 2 or adj(v // 2, w // 2))} for v in range(2 * q)]

def near_bipartite(N, g, frac, seed):
    """Deux camps : biparti g-regulier, puis des echanges au hasard (frac petit = presque biparti)."""
    n = N // 2
    A = from_edges(N, [(i, n + (i + s) % n) for i in range(n) for s in range(g)])
    rng = random.Random(5000 + 1000 * N + 10 * g + seed)
    return switch(A, rng, int(frac * N * g))

def check(A):
    g = len(A[0])
    assert all(len(x) == g and v not in x for v, x in enumerate(A))
    assert all(v in A[u] for v, x in enumerate(A) for u in x)
    return len(A), g

def gamma(A):
    N, g = check(A)
    M = (np.ones((N, N)) - np.eye(N)) / (N - 1)
    for v in range(N):
        for u in A[v]: M[v, u] -= 1 / g
    x = np.linalg.eigvalsh(M)
    assert x.max() < 1 - 1e-9 and x.min() > -1 + 1e-9, "serie divergente"
    s = float(np.sum((-np.log1p(-x) - x - x * x / 2) / 2))
    q = N / g - 1
    return s - q * q / (4 * N)

def norm_R(A):
    N, g = check(A)
    M = -np.ones((N, N)) / N
    for v in range(N):
        for u in A[v]: M[v, u] += 1 / g
    return float(np.max(np.abs(np.linalg.eigvalsh(M))))

def log_formula(N, g, gam):
    """log du membre de droite du Theoreme A (iii) : c^(g-1) W(g) exp(-g/6N + (g-1) gamma)."""
    logc = 0.5 * math.log(2) + 0.25
    logW = N * (math.lgamma(g + 1) - 0.5 * g * math.log(g))
    return (g - 1) * logc + logW - g / (6 * N) + (g - 1) * gam

def run(A, mode, *args, timeout=None):
    N, g = check(A)
    inp = f"{N} {g} " + " ".join(str(sum(1 << u for u in A[v])) for v in range(N))
    r = subprocess.run([EXE, mode, *map(str, args)], input=inp, capture_output=True, text=True, timeout=timeout)
    if r.returncode: raise RuntimeError(r.stderr)
    return r.stdout.split()
