# Objectif : quel coefficient k dans log T = const(N,g) + k log Z(G) (+ estimation par moindres carres) ; ajustement de la decroissance.
# Entrees : results/mc.jsonl, results/many.jsonl. Pas d'alea. Date : 2026-12-24.
import json, math, os, numpy as np
H = os.path.dirname(os.path.abspath(__file__))
L = lambda f: [json.loads(l) for l in open(os.path.join(H, "results", f))]
R = [r for r in L("mc.jsonl") if r["fam"] == "hosts" and not r["host"].startswith("biparti")]
print("N g | ecart-type de logT-k logZ pour k=g-2,g-1,g | k ajuste")
for G in sorted({(r["N"], r["g"]) for r in R}):
    s = [r for r in R if (r["N"], r["g"]) == G]; g = G[1]
    y = np.array([r["logT"] for r in s]); z = np.array([r["logZ"] for r in s])
    print(G, [round(float(np.std(y - k * z)), 4) for k in (g - 2, g - 1, g)], f"k={np.polyfit(z, y, 1)[0]:.2f}")
M = L("many.jsonl")
Ns = [10, 12, 14, 16, 18]
rms = [math.sqrt(max(np.mean([r["err"] ** 2 - r["se"] ** 2 for r in M if r["N"] == N]), 0)) for N in Ns]
for a in (10, 12):
    i = Ns.index(a)
    print(f"rms ~ N^-{-np.polyfit(np.log(Ns[i:]), np.log(rms[i:]), 1)[0]:.1f} (N={a}..18)", [round(v, 4) for v in rms[i:]])

# Meme ajustement sur les 24 hotes aleatoires (many.jsonl), ou logZ = (logT - D1)/(g-1) ; incertitude = erreur-type OLS.
from common import log_formula
print("N g-1 | k ajuste +- et | ecart-type de logT-k logZ pour k=g-2,g-1,g")
for N in (10, 12, 14, 16, 18, 20):
    s = [r for r in M if r["N"] == N]; g = N // 2
    y = np.array([r["err"] + log_formula(N, g, r["gamma"]) for r in s])
    z = (y - np.array([r["D1"] for r in s])) / (g - 1)
    (k, _), cov = np.polyfit(z, y, 1, cov=True)
    print(N, g - 1, f"{k:.3f} +- {math.sqrt(cov[0,0]):.3f}", [round(float(np.std(y - j * z)), 4) for j in (g - 2, g - 1, g)])
S = [r for r in L("mc.jsonl") if r["fam"] == "hosts" and r["host"].startswith(("alea", "circ", "paley"))]
print("hotes admis seuls (alea, circ, paley), k ajuste par groupe")
for G in sorted({(r["N"], r["g"]) for r in S}):
    s = [r for r in S if (r["N"], r["g"]) == G]
    print(G, G[1] - 1, f"{np.polyfit([r['logZ'] for r in s], [r['logT'] for r in s], 1)[0]:.2f}")
