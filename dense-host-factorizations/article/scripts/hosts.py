# Objectif : definition reproductible des hotes par groupe (N,g). Graines fixees dans les noms. Date : 2026-12-24.
from common import *

def is_bip_name(name): return name.startswith("biparti")

def group(N, g):
    n = N // 2
    H = {}
    for s in (1, 2, 3): H[f"alea{s}"] = random_regular(N, g, s)
    H["circ_alea"] = random_circulant(N, g, 1)
    if N == 2 * g and g in (5, 9): H["paley_double"] = paley_double(g)
    if 2 * g == N:
        H["presque_biparti_0.15"] = near_bipartite(N, g, 0.15, 1)
        H["presque_biparti_0.4"] = near_bipartite(N, g, 0.4, 1)
        H["biparti_temoin"] = near_bipartite(N, g, 0.0, 1)
    return H

def regular_family(N):
    """Complementaires de graphes de petit degre et graphe complet (hotes proches du graphe complet)."""
    H = {"K_N": complete(N),
         "K_N-couplage": complement(from_edges(N, [(2 * i, 2 * i + 1) for i in range(N // 2)])),
         "K_N-cycle": complement(circulant(N, [1])),
         "K_N-cubique": complement(random_regular(N, 3, 1))}
    return H
