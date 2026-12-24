"""Brute-force check of one_large_exact.py on K_7 and K_8 (independent enumeration).

Enumerates all d-factors of the current graph explicitly (itertools over edge
subsets is too slow, so factors are built vertex by vertex), and counts ordered
lists of edge-disjoint factors with the given small degrees.
Run: python bruteforce_check.py
"""
import itertools, sys
import one_large_exact as T


def factors(N, avail, d):
    """All d-regular spanning subgraphs (as frozensets of edges) of the graph avail."""
    res = []
    deg = [0] * N
    chosen = []
    def rec(v):
        if v == N:
            res.append(frozenset(chosen)); return
        need = d - deg[v]
        if need < 0:
            return
        cands = [w for w in range(v + 1, N) if (v, w) in avail and deg[w] < d]
        for S in itertools.combinations(cands, need):
            for w in S:
                deg[w] += 1; chosen.append((v, w))
            deg[v] += need
            rec(v + 1)
            deg[v] -= need
            for w in S:
                deg[w] -= 1; chosen.pop()
    rec(0)
    return res


def brute(N, small):
    full = frozenset((v, w) for v in range(N) for w in range(v + 1, N))
    def rec(i, avail):
        if i == len(small):
            return 1
        return sum(rec(i + 1, avail - F) for F in factors(N, avail, small[i]))
    return rec(0, full)


for N, degs in [(8, [1, 6]), (8, [1, 1, 5]), (8, [1, 1, 1, 4]), (8, [2, 5]), (8, [1, 2, 4]),
                (8, [2, 2, 3]), (7, [2, 2, 2]), (8, [1, 1, 2, 3])]:
    small = sorted(degs)[:-1]
    b = brute(N, small)
    d = T.count_lists(N, small)
    print(N, degs, b, d, "OK" if b == d else "MISMATCH", flush=True)
