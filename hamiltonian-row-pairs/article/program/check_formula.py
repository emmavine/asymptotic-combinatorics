# Checks of Section 3 on small cases, with t previous rows and all permutations which avoid them:
# (1) identity (3.4) between the probability of a single cycle and the principal minors; (2) n p against det_perp(I + X).
import itertools, numpy as np
rng = np.random.default_rng(1)
def rows(n, t, cyclic):
    if cyclic: return [tuple((c + r) % n for c in range(n)) for r in range(t)]
    R = []
    while len(R) < t:
        p = tuple(rng.permutation(n))
        if all(p[c] != q[c] for q in R for c in range(n)): R.append(p)
    return R
def per(B):
    k = len(B)
    if k == 0: return 1.0
    f = np.zeros(1 << k); f[0] = 1
    for S in range(1, 1 << k):
        i = bin(S).count("1") - 1
        f[S] = sum(B[i, c] * f[S ^ (1 << c)] for c in range(k) if S >> c & 1)
    return f[-1]
for n, t, cyc in ((7, 2, False), (7, 2, True), (8, 2, False), (8, 3, True)):
    R = rows(n, t, cyc); A = np.zeros((n, n)); 
    for q in R: A[np.arange(n), q] += 1
    G = 1 - A; j = n - t; inv = np.argsort(R[0]); tot = ham = 0
    for p in itertools.permutations(range(n)):
        if all(G[c, p[c]] for c in range(n)):
            tot += 1; x = k = 0
            while True:
                x = inv[p[x]]; k += 1
                if x == 0: break
            ham += k == n
    W = G[:, R[0]] / j; s = 0.0; pw = per(W)
    for k in range(1, n + 1):
        for S in itertools.combinations(range(n), k):
            T = [c for c in range(n) if c not in S]
            s -= (-1) ** k * k * np.linalg.det(W[np.ix_(S, S)]) * per(W[np.ix_(T, T)]) / pw
    X = A[:, R[0]] / j; Pi = np.ones((n, n)) / n
    d = np.linalg.det(np.eye(n) + X @ (np.eye(n) - Pi))
    print(f"n={n} t={t} {'cyclic' if cyc else 'random'}: n p = {n*ham/tot:.9f}, minors = {s:.9f}, det_perp(I+X) = {d:.4f}")
