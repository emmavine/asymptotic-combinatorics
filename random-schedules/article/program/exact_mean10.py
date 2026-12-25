"""Exact mean number of two-coloured 4-cycles in a uniform one-factorization of K_10.

Two disjoint perfect matchings of K_10 form a Hamiltonian cycle or a 4-cycle plus a 6-cycle. For each type we count
the one-factorizations of the complement; exchangeability of the rounds gives the law of the type of two rounds."""
from fractions import Fraction
from math import factorial

def edge_index(N):
    idx, k = {}, 0
    for a in range(N):
        for b in range(a + 1, N):
            idx[a, b] = k; k += 1
    return idx

def matchings(vs):
    if not vs:
        yield ()
        return
    a = vs[0]
    for i in range(1, len(vs)):
        for r in matchings(vs[1:i] + vs[i + 1:]):
            yield ((a, vs[i]),) + r

def count(N, removed):
    """Number of unordered one-factorizations of K_N minus the edges in `removed`."""
    idx = edge_index(N)
    bad = sum(1 << idx[min(e), max(e)] for e in removed)
    by = {b: [] for b in range(1, N)}
    for m in matchings(tuple(range(N))):
        mask = sum(1 << idx[e] for e in m)
        if not mask & bad:
            by[m[0][1]].append(mask)
    order = [b for b in range(1, N) if not (bad >> idx[0, b]) & 1]
    def rec(level, lists):
        if level == len(order):
            return 1
        b = min(lists, key=lambda x: len(lists[x]))
        rest = {c: l for c, l in lists.items() if c != b}
        total = 0
        for m in lists[b]:
            new = {c: [x for x in l if not x & m] for c, l in rest.items()}
            if all(new.values()) or not new:
                total += rec(level + 1, new)
        return total
    return rec(0, {b: by[b] for b in order})

cycle = lambda vs: [(vs[i], vs[(i + 1) % len(vs)]) for i in range(len(vs))]
ham = count(10, cycle(list(range(10))))
mix = count(10, cycle([0, 1, 2, 3]) + cycle([4, 5, 6, 7, 8, 9]))
n_ham = factorial(9) // 2                                   # Hamiltonian cycles of K_10, each a pair of matchings
n_mix = 210 * 3 * (factorial(5) // 2) * 2                   # (4-cycle, 6-cycle): two unordered pairs of matchings each
total = n_ham * ham + n_mix * mix                           # = 36 * (number of one-factorizations)
print('completions', ham, mix, 'one-factorizations of K_10:', Fraction(total, 36))
mean = Fraction(36 * n_mix * mix, total)
print('E X =', mean, float(mean), ' N(N-1)/8 =', 90 / 8)
