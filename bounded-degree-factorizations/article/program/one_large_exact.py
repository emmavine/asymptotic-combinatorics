"""Exact counts R(d) for lists with one large colour (Table 5 of the article).

R(d_1, ..., d_r) = number of ordered partitions of E(K_N) into regular spanning
subgraphs of degrees d_1..d_r.  The largest colour is the complement of the
others, so R = number of ordered lists of edge-disjoint regular spanning
subgraphs of K_N with the degrees of the small colours.

Method (exact, integer arithmetic): vertices are processed one at a time; an
unprocessed vertex carries the vector of its remaining demands in the small
colours.  Edges between unprocessed vertices are still all free, so the
unprocessed vertices are exchangeable and the state is the multiset of demand
vectors.  Processing a vertex chooses, for each small colour c, the partners
that receive an edge of colour c (each partner at most one colour); the number
of labelled choices is a product of multinomial coefficients.  The number of
completions depends only on the multiset, so any vertex may be processed next.

States are reduced modulo the permutations of the small colours of equal
degree, under which the number of completions is invariant.

Output: log R, log Phi, sum_i u(d_i)/N, eps = log R - log Phi - sum u/N, N*eps.
No randomness.  Run:  python one_large_exact.py
"""
import math, sys, time
from functools import lru_cache

sys.setrecursionlimit(10000)


def log_phi(N, degs):
    D = N - 1
    logc = 0.5 * math.log(2) + 0.25
    def logW(s):
        return N * (math.lgamma(s + 1) - 0.5 * s * math.log(s))
    return (len(degs) - 1) * logc + logW(D) - sum(logW(d) for d in degs)


def u(s):
    return -0.25 + 1.0 / (12 * s)


def colour_perms(small):
    """Permutations of the colours that preserve the degrees."""
    import itertools
    groups = {}
    for c, d in enumerate(small):
        groups.setdefault(d, []).append(c)
    perms = [list(range(len(small)))]
    for cols in groups.values():
        new = []
        for p in perms:
            for q in itertools.permutations(cols):
                pp = list(p)
                for src, dst in zip(cols, q):
                    pp[src] = p[dst]
                new.append(pp)
        perms = new
    return perms


def canon(state, perms):
    """Canonical form of a multiset of demand vectors under colour permutations
    preserving the degrees (the number of completions is invariant)."""
    best = None
    for p in perms:
        key = tuple(sorted((tuple(t[p[c]] for c in range(len(p))), n) for t, n in state))
        if best is None or key < best:
            best = key
    return best


def count_lists(N, small):
    """Number of ordered lists of edge-disjoint regular spanning subgraphs of K_N
    with degrees small[0..m-1]."""
    m = len(small)
    perms = colour_perms(small)
    start = ((tuple(small), N),)

    @lru_cache(maxsize=None)
    def f(state):
        if not state:
            return 1
        # pick the type with the largest total demand
        idx = max(range(len(state)), key=lambda i: (sum(state[i][0]), state[i][0]))
        tv, nv = state[idx]
        rest = list(state)
        if nv == 1:
            rest.pop(idx)
        else:
            rest[idx] = (tv, nv - 1)
        need = list(tv)
        total = 0
        # enumerate distributions over the types of rest
        L = len(rest)

        def rec(i, need, ways, newtypes):
            nonlocal total
            if i == L:
                if any(need):
                    return
                # build new state
                acc = {}
                for t, n in newtypes:
                    if n and any(t):
                        acc[t] = acc.get(t, 0) + n
                key = canon(tuple(acc.items()), perms)
                total += ways * f(key)
                return
            t, n = rest[i]
            cols = [c for c in range(m) if t[c] > 0 and need[c] > 0]
            # choose y_c for c in cols, sum <= n
            def rec2(j, left, y, w):
                if j == len(cols):
                    newt = [(t, n - sum(y.values()))]
                    nd = list(need)
                    for c, yc in y.items():
                        if yc:
                            tt = list(t); tt[c] -= 1
                            newt.append((tuple(tt), yc))
                            nd[c] -= yc
                    rec(i + 1, nd, ways * w, newtypes + newt)
                    return
                c = cols[j]
                for yc in range(0, min(need[c], left) + 1):
                    y[c] = yc
                    rec2(j + 1, left - yc, y, w * math.comb(left, yc))
                del y[c]
            rec2(0, n, {}, 1)

        # quick feasibility: total available partners per colour
        rec(0, need, 1, [])
        return total

    return f(start)


def report(N, degs):
    degs = sorted(degs)
    small, big = degs[:-1], degs[-1]
    assert sum(degs) == N - 1 and all(N * d % 2 == 0 for d in degs)
    t0 = time.time()
    R = count_lists(N, small)
    dt = time.time() - t0
    lR = math.log(R)
    lP = log_phi(N, degs)
    su = sum(u(d) for d in degs) / N
    eps = lR - lP - su
    return dict(N=N, degs=degs, R=R, logR_Phi=lR - lP, su=su, eps=eps, Neps=N * eps, t=dt)


CHECKS = [  # known exact values: (N, degrees, R)
    (11, [2, 8], 3026655),           # 2-factors of K_11 (article, Table 3)
    (6, [1, 1, 1, 2], None), (8, [1, 3, 3], None), (8, [1, 1, 1, 4], None),
]

CASES = [
    # perfect matchings plus one large factor: F(N,k) of Hasheminezhad-McKay
    (10, [1, 1, 1, 1, 5]), (10, [1, 1, 1, 6]), (10, [1, 1, 7]),
    (12, [1, 1, 1, 1, 1, 6]), (12, [1, 1, 1, 1, 7]), (12, [1, 1, 1, 8]),
    (14, [1, 1, 1, 1, 1, 1, 7]), (14, [1, 1, 1, 1, 1, 8]), (14, [1, 1, 1, 1, 9]),
    # mixed small colours plus one large factor
    (12, [1, 1, 2, 2, 5]), (12, [1, 2, 3, 5]), (12, [2, 2, 7]), (12, [1, 2, 8]),
    (11, [2, 2, 6]), (13, [2, 2, 8]), (13, [2, 2, 2, 6]), (13, [2, 4, 6]),
    (14, [1, 1, 2, 2, 7]),
]

LIMIT = 900  # seconds per case; a case that exceeds it is reported as such


def row(r):
    return "| %d | %s | %+.4f | %+.4f | %+.5f | %+.3f | %d | %.0fs |" % (
        r["N"], ",".join(map(str, r["degs"])), r["su"], r["logR_Phi"], r["eps"],
        r["Neps"], r["R"], r["t"])


if __name__ == "__main__":
    import subprocess
    which = sys.argv[1] if len(sys.argv) > 1 else "all"
    if which == "one":
        N = int(sys.argv[2]); degs = list(map(int, sys.argv[3:]))
        print(row(report(N, degs)), flush=True)
        sys.exit(0)
    if which in ("checks", "all"):
        for N, degs, R in CHECKS:
            r = report(N, degs)
            print("check", N, degs, r["R"], "expected", R, "eps=%+.4f" % r["eps"], flush=True)
    if which in ("cases", "all"):
        print("| N | degrees | sum u/N | log R/Phi | eps | N eps | R | time |")
        print("|---:|---|---:|---:|---:|---:|---:|---:|", flush=True)
        for N, degs in CASES:
            try:
                out = subprocess.run([sys.executable, __file__, "one", str(N)] + list(map(str, degs)),
                                     capture_output=True, text=True, timeout=LIMIT)
                print(out.stdout.strip() or out.stderr.strip()[-200:], flush=True)
            except subprocess.TimeoutExpired:
                print("| %d | %s | not computed (more than %d s) |" % (N, ",".join(map(str, sorted(degs))), LIMIT), flush=True)
