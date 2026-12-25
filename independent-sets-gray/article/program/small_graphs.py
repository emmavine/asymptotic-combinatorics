"""Bipartite graphs with few vertices (Section 11 of the paper, question 3).

For every bipartite graph G with n <= N vertices, up to isomorphism, the program computes the
signed sum s(G) of the independent sets. If s(G) = 0 it looks for a Hamilton cycle of the graph
I(G) of independent sets, and if s(G) = 1 or -1 for a Hamilton path. The search is a randomised
heuristic (fixed seed), but every cycle or path found is checked step by step, so "found" is a
proof; a failure of the heuristic would be reported as "undecided". The graph K_1 is the only
one for which I(G) has fewer than three vertices, hence no cycle although s = 0: it violates the
criterion and is reported as such.

Usage: python small_graphs.py [N]       (default 10, as in the paper)
"""
import random
import sys


def refine(adj, colour):
    """Coarsest stable colouring finer than the given one, with invariant colour names."""
    n = len(adj)
    while True:
        key = [(colour[v], sorted(colour[w] for w in range(n) if adj[v] >> w & 1)) for v in range(n)]
        names = {}
        for k in sorted(key):
            names.setdefault(str(k), len(names))
        new = [names[str(k)] for k in key]
        if len(names) == len(set(colour)):
            return new
        colour = new


def canonical(adj, colour=None):
    """Canonical form: least adjacency matrix over the leaves of an individualisation tree."""
    n = len(adj)
    colour = refine(adj, colour or [0] * n)
    classes = [[v for v in range(n) if colour[v] == c] for c in range(max(colour) + 1)]
    cell = next((c for c in classes if len(c) > 1), None)
    if cell is None:
        return tuple(sum(1 << colour[w] for w in range(n) if adj[v] >> w & 1)
                     for v in sorted(range(n), key=colour.__getitem__))
    best, tried = None, []
    for v in cell:
        # two vertices with the same other neighbours are exchanged by an automorphism
        if any(adj[u] & ~(1 << v) == adj[v] & ~(1 << u) for u in tried):
            continue
        tried.append(v)
        form = canonical(adj, [2 * c + (c == colour[v] and w != v) for w, c in enumerate(colour)])
        best = form if best is None else min(best, form)
    return best


def is_bipartite(adj):
    side = {}
    for root in range(len(adj)):
        if root in side:
            continue
        side[root], todo = 0, [root]
        while todo:
            v = todo.pop()
            for w in range(len(adj)):
                if adj[v] >> w & 1:
                    if w not in side:
                        side[w] = 1 - side[v]
                        todo.append(w)
                    elif side[w] == side[v]:
                        return False
    return True


def extend(graphs):
    """Bipartite graphs with one more vertex: add a vertex whose degree is minimal in the result."""
    found = set()
    for adj in graphs:
        n = len(adj)
        for nb in range(1 << n):
            d = nb.bit_count()
            if all(adj[v].bit_count() + (nb >> v & 1) >= d for v in range(n)):
                new = [adj[v] | (nb >> v & 1) << n for v in range(n)] + [nb]
                if is_bipartite(new):
                    found.add(canonical(new))
    return sorted(found)


def independent_sets(adj):
    sets = [0]
    for v in range(len(adj)):
        sets += [S | 1 << v for S in sets if not S & adj[v]]
    return sets


def hamilton_cycle(nb, rng, restarts=200):
    """Longest-path heuristic with rotations. Returns a list of all vertices, or None."""
    size = len(nb)
    for _ in range(restarts):
        path = [rng.randrange(size)]
        position = {path[0]: 0}
        for _ in range(40 * size):
            end = path[-1]
            free = [w for w in nb[end] if w not in position]
            if free:
                w = min(free, key=lambda w: (sum(x not in position for x in nb[w]), rng.random()))
                position[w] = len(path)
                path.append(w)
                continue
            if len(path) == size and path[0] in nb[end]:
                return path
            i = position[rng.choice(nb[end])] + 1
            path[i:] = reversed(path[i:])
            for j in range(i, len(path)):
                position[path[j]] = j
    return None


def test(adj, rng):
    """'found', 'not required' (|s| > 1), 'no cycle (K_1)' or 'undecided'."""
    sets = independent_sets(adj)
    s = sum((-1) ** S.bit_count() for S in sets)
    if abs(s) > 1:
        return "not required"
    if len(sets) < 3:  # only for K_1: s = 0, but I(K_1) is a single edge
        return "no cycle (K_1)"
    index = {S: i for i, S in enumerate(sets)}
    nb = [[index[S ^ 1 << v] for v in range(len(adj)) if S ^ 1 << v in index] for S in sets]
    if s:  # an extra vertex joined to the larger class: a cycle through it is a Hamilton path
        larger = [i for i, S in enumerate(sets) if (-1) ** S.bit_count() == s]
        for i in larger:
            nb[i].append(len(sets))
        nb.append(larger)
    cycle = hamilton_cycle(nb, rng)
    if cycle is None:
        return "undecided"
    # independent check of the cycle or path
    if s:
        i = cycle.index(len(sets))
        cycle = cycle[i + 1:] + cycle[:i]
    walk = [sets[i] for i in cycle]
    steps = list(zip(walk, walk[1:] if s else walk[1:] + walk[:1]))
    assert sorted(walk) == sorted(sets) and all((S ^ T).bit_count() == 1 for S, T in steps)
    return "found"


def main():
    last = int(sys.argv[1]) if len(sys.argv) > 1 else 10
    graphs = [(0,)]
    for n in range(1, last + 1):
        if n > 1:
            graphs = extend(graphs)
        rng, count = random.Random(n), {}
        for adj in graphs:
            result = test(adj, rng)
            count[result] = count.get(result, 0) + 1
            if result == "undecided":
                print("undecided:", adj)
        text = ", ".join(f"{k}: {count[k]}" for k in sorted(count))
        print(f"n = {n}: {len(graphs)} bipartite graphs; {text}", flush=True)


if __name__ == "__main__":
    main()
