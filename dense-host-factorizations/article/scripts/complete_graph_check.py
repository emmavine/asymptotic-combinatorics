# Objectif : formule explicite (Theoreme A (iii)) contre les valeurs publiees de K_N, N=4..14 (OEIS A000438). Parametres : aucun ; pas d'alea.
# Recalcul exact independant du compte pour N<=10 (entiers). Date : 2026-12-24.
import math
from common import *
A000438 = {4: 1, 6: 6, 8: 6240, 10: 1225566720, 12: 252282619805368320, 14: 98758655816833727741338583040}

def brute(N):  # second code, le plus simple possible
    matchings = []
    def pm(free, cur):
        if not free: matchings.append(frozenset(cur)); return
        v = min(free)
        for u in free - {v}: pm(free - {u, v}, cur + [(v, u)])
    pm(frozenset(range(N)), [])
    def rec(rem):
        if not rem: return 1
        e = min(rem)
        return sum(rec(rem - m) for m in matchings if e in m and m <= rem)
    return rec(frozenset((i, j) for i in range(N) for j in range(i + 1, N)))

print("N  exact_ordonne  log(exact)-log(formule)  xN  xN^2")
for N, u in A000438.items():
    if N <= 8: assert brute(N) == u
    if N <= 10: assert int(float(run(complete(N), "exact")[0]) / math.factorial(N - 1) + .5) == u
    T = u * math.factorial(N - 1)
    g = N - 1
    e = math.log(T) - log_formula(N, g, gamma(complete(N)))
    print(f"{N} {T} {e:+.5f} {e*N:+.3f} {e*N*N:+.2f}")
