"""Exact checks for the paper "Gray codes for independent sets in graphs of bounded degree".

1. The explicit graph H of Section 3 (114 vertices, maximum degree 38): signed sum of its
   independent sets, signed sum over the family A, size of the frontier Z.
2. The three rational inequalities of Lemma 4.4.
3. The numerical conditions m >= 300000 and m >= 258578 of Section 1.2.
Integers and fractions only; no random numbers; no library outside the standard one.
"""
from fractions import Fraction
from functools import lru_cache


def explicit_graph():
    """Adjacency bit masks of H, and the side of each vertex (+1 left, -1 right, 0 other)."""
    side, left, right, edges = [], {}, {}, set()

    def new(k, s):
        first = len(side)
        side.extend([s] * k)
        return list(range(first, first + k))

    def join(P, Q):
        edges.update(frozenset((p, q)) for p in P for q in Q if p != q)

    # group A0: triangle l, r, o; two more vertices adjacent to each other and to r
    left["A0"], right["A0"] = new(1, 1), new(1, -1)
    rest = left["A0"] + right["A0"] + new(1, 0)
    join(rest, rest)
    aux = right["A0"] + new(2, 0)
    join(aux, aux)
    # group A1: clique with sides of size 4 and a private vertex
    left["A1"], right["A1"] = new(4, 1), new(4, -1)
    rest = left["A1"] + right["A1"] + new(1, 0)
    join(rest, rest)
    # groups B0, ..., B9: cliques with sides of size 5
    for i in range(10):
        left[i], right[i] = new(5, 1), new(5, -1)
        join(left[i] + right[i], left[i] + right[i])
    # an arrow g -> h joins the left side of g to the right side of h
    arrows = [("A0", "A1"), ("A1", "A0")]
    for i in range(10):
        a = "A0" if i < 5 else "A1"
        arrows += [(a, i), (i, a)]
        arrows += [(i, (i + c) % 10) for c in range(1, 6)]
    for g, h in arrows:
        join(left[g], right[h])

    adj = [0] * len(side)
    for e in edges:
        p, q = e
        adj[p] |= 1 << q
        adj[q] |= 1 << p
    return adj, side, len(edges)


def is_connected(adj):
    seen, todo = 1, [0]
    while todo:
        new = adj[todo.pop()] & ~seen
        seen |= new
        todo += [i for i in range(len(adj)) if new >> i & 1]
    return seen == (1 << len(adj)) - 1


def distribution(adj, side):
    """Number of independent sets S by (sum of side over S, parity of |S|).

    Uses only I(G) = I(G - v) + I(G - N[v]); the structure of the graph is not used.
    """
    order = sorted(range(len(adj)), key=lambda v: -adj[v].bit_count())

    @lru_cache(maxsize=None)
    def count(U):
        if not U:
            return {(0, 0): 1}
        v = next(i for i in order if U >> i & 1)
        rest = U & ~(1 << v)
        result = dict(count(rest))
        for (d, parity), c in count(rest & ~adj[v]).items():
            key = (d + side[v], parity ^ 1)
            result[key] = result.get(key, 0) + c
        return result

    return count((1 << len(adj)) - 1)


def check_graph():
    adj, side, edges = explicit_graph()
    table = distribution(adj, side)
    total = sum(table.values())
    signed = sum(c * (-1) ** p for (d, p), c in table.items())
    signed_A = sum(c * (-1) ** p for (d, p), c in table.items() if d > 0)
    frontier = sum(c for (d, p), c in table.items() if d == 0)
    degree = max(a.bit_count() for a in adj)
    print("explicit graph:", len(adj), "vertices,", edges, "edges, maximum degree", degree)
    print("  independent sets:", total)
    print("  signed sum over all independent sets:", signed)
    print("  signed sum over A = {|X| > |Y|}:", signed_A, "= -4^11")
    print("  frontier Z = {|X| = |Y|}:", frontier, "< 4^11 =", 4 ** 11)
    print("  every matching leaves at least", 4 ** 11 - frontier, "members of A uncovered")
    assert len(adj) == 114 and degree == 38 and is_connected(adj)
    assert signed == 0 and signed_A == -4 ** 11 and frontier < 4 ** 11
    # the bound computed by hand in Section 3
    hand = 12 * (1 + 40 * 5 ** 2 + 40 * 5 ** 4) + (30 + 26) * (50 + 60 * 5 ** 3 + 10 * 5 ** 5)
    print("  bound by hand for the frontier:", hand)
    assert frontier <= hand < 4 ** 11


def check_certificate():
    z, u = Fraction(55, 327), Fraction(64, 255)
    a = 2 * (1-2*z)**2 * (1-z-u)**5 * (1-z/2) / (z * (1-z)**6 * (1-z/4))
    b = 5 * (1-2*u)**6 * (1-z-u) / (u * (1-u)**6)
    c = (2 * (1-z)**12 * (1-u)**60 * (1-z/4)**8
         / (4**6 * (1-2*z)**2 * (1-2*u)**30 * (1-z-u)**10 * (1-z/2)**4))
    assert a < 1 and b < 1 and c < Fraction(9993, 10000)
    print("certificate at z = 55/327, u = 64/255: the three inequalities hold (rounded values",
          ", ".join(f"{float(t):.7f}" for t in (a, b, c)) + ")")


def check_threshold():
    for m in (300000, 258578):
        assert 10 * 12*m*(m+1)**3*(5*m+1)**8*(4*m+1) * 9993**m < 10000**m
        print(f"m = {m}: 12m(m+1)^3(5m+1)^8(4m+1)(9993/10000)^m < 1/10")


if __name__ == "__main__":
    check_graph()
    check_certificate()
    check_threshold()
