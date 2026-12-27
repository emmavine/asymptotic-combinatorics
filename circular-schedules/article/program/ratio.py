"""Exact check of Lemma 3.1: Z(K_N - F - M0)/Z(K_N - F) against g_N(t) = prod_{i<n} (1 - 1/(j + 2i/j)), j = N-1-t,
where F is a union of t disjoint random perfect matchings. Z is computed exactly by dynamic programming."""
import random
random.seed(3)


def count(adj, N):
    cur = {0: 1}
    for v in range(N):
        new = {}
        for used, c in cur.items():
            if used >> v & 1:
                new[used] = new.get(used, 0) + c
                continue
            t = adj[v] & ~used & ~((1 << (v + 1)) - 1)
            while t:
                b = t & -t
                t -= b
                new[used | b] = new.get(used | b, 0) + c
        cur = {}
        for used, c in new.items():
            used &= ~((1 << (v + 1)) - 1)
            cur[used] = cur.get(used, 0) + c
    return cur[0]


def add_matching(F, N):
    while True:
        p = list(range(N))
        random.shuffle(p)
        if all(p[2 * i + 1] not in F[p[2 * i]] for i in range(N // 2)):
            for i in range(N // 2):
                a, b = p[2 * i], p[2 * i + 1]
                F[a].add(b)
                F[b].add(a)
            return


def Z(F, N):
    full = (1 << N) - 1
    return count([full & ~(1 << v) & ~sum(1 << w for w in F[v]) for v in range(N)], N)


print("largest value of |ratio/g - 1| N^2/(t+1) over 4 random F")
for N in (12, 16, 20, 24):
    for t in (0, 1, 2, 3):
        j, g = N - 1 - t, 1.0
        for i in range(N // 2):
            g *= 1 - 1 / (j + 2 * i / j)
        worst = 0
        for _ in range(4):
            F = [set() for _ in range(N)]
            for _ in range(t):
                add_matching(F, N)
            z = Z(F, N)
            add_matching(F, N)
            worst = max(worst, abs(Z(F, N) / z / g - 1))
        print(N, t, "%.3f" % (worst * N * N / (t + 1)))
