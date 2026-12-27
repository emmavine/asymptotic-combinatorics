"""Reads the output of `sample`. Degrees, second largest eigenvalue in modulus, circular orders of all the rounds
(a cycle which is found is a proof; for N <= 12 the search is exhaustive, otherwise a failure proves nothing), and
groupings of the other rounds in Hamiltonian pairs, for every omitted round (exact, maximum matching)."""
import random
import sys
import networkx as nx
import numpy as np
random.seed(1)


def exhaustive(A):
    D = len(A)
    adj = [sum(1 << j for j in range(D) if A[i][j]) for i in range(D)]
    reach = {1: 1}
    for _ in range(D - 1):
        new = {}
        for m, e in reach.items():
            while e:
                b = e & -e
                e -= b
                t = adj[b.bit_length() - 1] & ~m
                while t:
                    q = t & -t
                    t -= q
                    new[m | q] = new.get(m | q, 0) | q
        reach = new
    return any(e & adj[0] for e in reach.values())


def rotations(A, tries=60):
    D = len(A)
    nb = [np.flatnonzero(r).tolist() for r in A]
    if min(map(len, nb)) < 2:
        return False
    for _ in range(tries):
        P = [random.randrange(D)]
        on = {P[0]}
        for _ in range(60 * D):
            if random.random() < .03:
                P.reverse()
            x = P[-1]
            free = [y for y in nb[x] if y not in on]
            if free:
                y = min(free, key=lambda y: sum(z not in on for z in nb[y]))
                P.append(y)
                on.add(y)
                continue
            if len(P) == D and A[x][P[0]]:
                assert sorted(P) == list(range(D)) and all(A[P[i - 1]][P[i]] for i in range(D))
                return True
            i = P.index(random.choice(nb[x]))
            P[i + 1:] = P[i + 1:][::-1]
    return False


def all_groupings(A):
    G = nx.from_numpy_array(A)
    for i in range(len(A)):
        H = G.copy()
        H.remove_node(i)
        if 2 * len(nx.max_weight_matching(H, maxcardinality=True)) < len(A) - 1:
            return False
    return True


N = int(sys.argv[1])
mean, low, high, second, circle, group, small, count = [], [], [], [], 0, 0, 0, 0
for line in sys.stdin:
    A = np.array([[int(c) for c in w] for w in line.split()])
    d = A.sum(1)
    e = np.linalg.eigvalsh(A.astype(float))
    count += 1
    mean.append(d.mean())
    low.append(d.min())
    high.append(d.max())
    second.append(max(e[-2], -e[0]))
    small += d.min() < 2
    circle += exhaustive(A.tolist()) if N <= 12 else rotations(A)
    group += all_groupings(A)
d0 = np.sqrt(np.pi / 2) * np.exp(.5) * (N - 1) / N ** .5
print("N=%d samples=%d mean degree/d0=%.3f mean of min degree/d0=%.2f of max degree/d0=%.2f second eigenvalue/d0=%.3f "
      "circle found=%d (min degree<2: %d) all groupings=%d"
      % (N, count, np.mean(mean) / d0, np.mean(low) / d0, np.mean(high) / d0, np.mean(second) / d0, circle, small, group))
