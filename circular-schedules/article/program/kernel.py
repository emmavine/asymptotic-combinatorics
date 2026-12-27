"""Exact spectrum of the kernel R(M,B) = 1[M u B Hamiltonian]/p on the perfect matchings of K_N, N = 4, 6, 8, 10."""
import numpy as np
from collections import Counter
from math import factorial


def matchings(V):
    if not V:
        yield ()
        return
    for i in range(1, len(V)):
        for t in matchings(V[1:i] + V[i + 1:]):
            yield ((V[0], V[i]),) + t


for N in (4, 6, 8, 10):
    n, P = N // 2, list(matchings(tuple(range(N))))
    K = len(P)
    A = np.zeros((K, N), int)
    for k, p in enumerate(P):
        for a, b in p:
            A[k, a], A[k, b] = b, a
    H = np.zeros((K, K))
    for k in range(K):
        x, length, done = np.zeros(K, int), np.zeros(K, int), np.zeros(K, bool)
        for _ in range(n):
            x = A[np.arange(K), A[k][x]]
            length += ~done
            done |= x == 0
        H[k] = length == n
    r = 2 ** (n - 1) * factorial(n - 1)
    assert (H.sum(1) == r).all()
    ev = sorted(np.linalg.eigvalsh(H / r), key=lambda e: -abs(e))
    values = Counter(round(float(e), 7) + 0.0 for e in ev)
    print("N", N, " p = %d/%d" % (r, K), " 1/(N-2) = %.6f" % (1 / (N - 2)), " largest eigenvalues in modulus, with multiplicity:",
          "  ".join("%.6f (%d)" % t for t in sorted(values.items(), key=lambda t: (-abs(t[0]), t[0]))[:3]))
