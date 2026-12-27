"""Exact enumeration of the one-factorizations of K_6 and K_8 (order of the rounds forgotten).
For each one: the graph Gamma of Hamiltonian pairs of rounds, the number of circular orders of all the rounds
(up to rotation and reflection), and, for each omitted round, the number of groupings of the others in Hamiltonian pairs."""
from collections import Counter
from functools import lru_cache
from itertools import combinations


def matchings(V):
    if not V:
        yield ()
        return
    for i in range(1, len(V)):
        for tail in matchings(V[1:i] + V[i + 1:]):
            yield ((V[0], V[i]),) + tail


def hamiltonian(a, b, N):
    pa = {x: y for e in a for x, y in (e, e[::-1])}
    pb = {x: y for e in b for x, y in (e, e[::-1])}
    x, steps = 0, 0
    while True:
        x = pb[pa[x]]
        steps += 2
        if x == 0:
            return steps == N


def orders(A):
    """number of Hamilton cycles of the graph given by neighbourhood masks"""
    @lru_cache(None)
    def paths(x, todo):
        if not todo:
            return A[x] & 1
        s, left = 0, todo & A[x]
        while left:
            bit = left & -left
            left -= bit
            s += paths(bit.bit_length() - 1, todo - bit)
        return s
    return paths(0, (1 << len(A)) - 2) // 2


def groupings(A, omitted):
    @lru_cache(None)
    def count(todo):
        if not todo:
            return 1
        bit = todo & -todo
        rest = todo - bit
        s, c = 0, rest & A[bit.bit_length() - 1]
        while c:
            e = c & -c
            c -= e
            s += count(rest - e)
        return s
    return count(((1 << len(A)) - 1) ^ (1 << omitted))


def run(N):
    P = list(matchings(tuple(range(N))))
    edges = {e: i for i, e in enumerate(combinations(range(N), 2))}
    E = [sum(1 << edges[e] for e in p) for p in P]
    through = [[i for i, m in enumerate(E) if m >> j & 1] for j in range(len(edges))]
    ham = [[hamiltonian(a, b, N) for b in P] for a in P]

    def fill(todo):
        if not todo:
            yield ()
            return
        for i in through[(todo & -todo).bit_length() - 1]:
            if E[i] & todo == E[i]:
                for tail in fill(todo ^ E[i]):
                    yield (i,) + tail
    data, example = Counter(), {}
    for F in fill((1 << len(edges)) - 1):
        A = tuple(sum(1 << j for j, k in enumerate(F) if ham[i][k]) for i in F)
        key = (tuple(sorted(a.bit_count() for a in A)), orders(A), tuple(sorted(groupings(A, i) for i in range(N - 1))))
        data[key] += 1
        example.setdefault(key, (F, A))
    print("N =", N, " one-factorizations:", sum(data.values()), " with a circular order:",
          sum(v for k, v in data.items() if k[1]), " with a grouping for every omitted round:",
          sum(v for k, v in data.items() if k[2][0]))
    for key, v in sorted(data.items()):
        print("  number", v, " degrees", key[0], " circular orders", key[1], " groupings", key[2])
        F, A = example[key]
        print("    example:", " | ".join(" ".join("%d%d" % (a + 1, b + 1) for a, b in P[i]) for i in F))
        print("    Hamiltonian pairs:", " ".join("%d%d" % (i + 1, j + 1) for i, j in combinations(range(N - 1), 2) if A[i] >> j & 1))


run(6)
run(8)
