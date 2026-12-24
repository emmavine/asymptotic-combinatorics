"""Exact small cases for the two formulas of the article (standard library only).

(1) R(n; d_0,...,d_k): ordered partitions of E(K_n) into regular graphs of degrees d_0,...,d_k,
    compared with R' of Theorem 1.
(2) Number of d-factors of the complete tripartite graph K_{m,m,m}, which is not pseudo-random,
    compared with the right-hand side of Theorem 2 and with the pseudo-random formula (1.5).
"""
from functools import lru_cache
from math import comb, exp, factorial, lgamma, log

LOG_C = 0.5 * log(2) + 0.25


def log_w(n, s):
    return n * (lgamma(s + 1) - 0.5 * s * log(s))


def choices(items, need):
    """Ways to give one edge of colour c to need[c] vertices; items = [(type, multiplicity)].
    Yields (new list of types, number of ways)."""
    if not items:
        if not any(need):
            yield [], 1
        return
    (t, mult), rest = items[0], items[1:]

    def split(c, left, need, new, ways):
        if c == len(need):
            if left == 0:
                yield tuple(need), new, ways
            return
        top = min(left, need[c]) if t[c] > 0 else 0
        for a in range(top + 1):
            u = t[:c] + (t[c] - 1,) + t[c + 1:]
            nd = need[:c] + (need[c] - a,) + need[c + 1:]
            yield from split(c + 1, left - a, nd, new + [u] * a, ways * comb(left, a))

    for nd, new, ways in split(0, mult, tuple(need), [], 1):
        for tail, w2 in choices(rest, nd):
            yield new + tail, ways * w2


def grouped(vectors):
    out = {}
    for t in vectors:
        out[t] = out.get(t, 0) + 1
    return sorted(out.items())


def count_partitions(degrees):
    """Exact value of R(n; degrees), n = 1 + sum(degrees)."""
    n = sum(degrees) + 1

    @lru_cache(maxsize=None)
    def f(state):
        if not state:
            return 1
        return sum(w * f(tuple(sorted(new))) for new, w in choices(grouped(state[1:]), state[0]))

    return f(tuple([tuple(degrees)] * n))


def picks(state, k):
    """state[i] = number of vertices still needing i+1 edges; choose k of the vertices, one edge each."""
    def rec(j, left, cur, ways):
        if j == len(state):
            if left == 0:
                yield tuple(cur), ways
            return
        for t in range(min(left, state[j]) + 1):
            c = list(cur)
            c[j] -= t
            if j > 0:
                c[j - 1] += t
            yield from rec(j + 1, left - t, c, ways * comb(state[j], t))
    yield from rec(0, k, list(state), 1)


def count_tripartite_factors(m, d):
    """Exact number of d-factors of K_{m,m,m}."""
    pick = lru_cache(maxsize=None)(lambda s, k: list(picks(s, k)))
    full = (0,) * (d - 1) + (m,)
    current = {(full, full): 1}
    for _ in range(m):                       # vertices of the first class
        following = {}
        for (a, b), w in current.items():
            for k in range(d + 1):
                for a2, w1 in pick(a, k):
                    for b2, w2 in pick(b, d - k):
                        following[a2, b2] = following.get((a2, b2), 0) + w * w1 * w2
        current = following

    @lru_cache(maxsize=None)
    def bipartite(a, b):                     # the edges between the other two classes
        j = next((i for i in range(d) if a[i]), None)
        if j is None:
            return 0 if any(b) else 1
        a2 = a[:j] + (a[j] - 1,) + a[j + 1:]
        return sum(w * bipartite(a2, b2) for b2, w in pick(b, j + 1))

    return sum(w * bipartite(a, b) for (a, b), w in current.items())


def main():
    print("(1) partitions of K_n: exact value / R'")
    print("  n  degrees          ratio   n(1-ratio)")
    for degs in [(3, 2, 2), (4, 2, 2), (3, 3, 3), (5, 3, 3), (4, 4, 3), (4, 4, 4),
                 (2, 2, 2, 2), (3, 2, 2, 2)]:
        n = sum(degs) + 1
        exact = count_partitions(degs)
        pred = (len(degs) - 1) * LOG_C + log_w(n, n - 1) - sum(log_w(n, d) for d in degs)
        ratio = exp(log(exact) - pred)
        print(f" {n:2d}  {str(degs):15s} {ratio:.4f}   {n * (1 - ratio):.3f}", flush=True)
    print("(2) d-factors of K_(m,m,m): exact value / formula")
    print("  n   g  d   Theorem 2   n(1-ratio)   pseudo-random formula")
    for m, d in [(3, 2), (4, 3), (4, 4), (5, 4), (6, 4), (6, 5), (8, 3), (12, 2)]:
        n, g = 3 * m, 2 * m
        exact = log(count_tripartite_factors(m, d))
        w = log_w(n, g) - log_w(n, d) - log_w(n, g - d)
        # signless Laplacian of K_{m,m,m}: 4m once, m twice, 2m with multiplicity 3m-3
        log_det = log(2) + 2 * log(0.5)
        r2 = exp(exact - (log(2) - n / (4 * g) - 0.5 * log_det + w))
        r1 = exp(exact - (LOG_C + w))
        print(f" {n:2d}  {g:2d} {d:2d}   {r2:.4f}      {n * (1 - r2):.3f}        {r1:.4f}", flush=True)


if __name__ == "__main__":
    main()
