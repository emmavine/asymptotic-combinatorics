# Objectif : test decisif (pente de Delta log T contre (g-1) Delta gamma), Theoreme A (i) et (ii), erreur de (iii), decroissance de l'erreur.
# Entree : results/mc.jsonl. Sorties : console, results/pente.svg. Bootstrap : seed 1, 2000 tirages. Date : 2026-12-24.
import json, math, numpy as np, os
from common import *
from hosts import *
R = [json.loads(l) for l in open(os.path.join(HERE, "results", "mc.jsonl"))]
R = [r for r in R if r["fam"] == "hosts"]
groups = sorted({(r["N"], r["g"]) for r in R})

def point2(A, logZ):
    N, g = check(A)
    M = -np.ones((N, N)) / N
    for v in range(N):
        for u in A[v]: M[v, u] += 1 / g
    x = np.linalg.eigvalsh(M)
    if x.min() < -1 + 1e-9: return None
    s = float(np.sum((np.log1p(x) - x + x * x / 2) / -2))   # sum_{l>=3} (-1)^l x^l/(2l)
    q = N / g - 1; n = N // 2
    lm = sum(math.log(k) for k in range(1, N, 2))
    return logZ - (lm + n * math.log(g / N) + .5 + q / 4 + s - (q * q + 2 * q) / (6 * N))

for r in R:
    A = group(r["N"], r["g"])[r["host"]]
    r["D1"] = r["logT"] - (r["g"] - 1) * r["logZ"]
    r["e2"] = point2(A, r["logZ"])

def fit(rows, key, seed=1):
    """pente commune, ordonnee a l'origine par groupe (N,g) ; IC par bootstrap des hotes."""
    def slope(rs):
        num = den = 0
        for G in groups:
            s = [r for r in rs if (r["N"], r["g"]) == G]
            if not s: continue
            x = np.array([(r["g"] - 1) * r[key] for r in s]); y = np.array([r["logT"] for r in s])
            num += ((x - x.mean()) * (y - y.mean())).sum(); den += ((x - x.mean()) ** 2).sum()
        return num / den
    rng = np.random.default_rng(seed)
    bs = [slope([rows[i] for i in rng.integers(0, len(rows), len(rows))]) for _ in range(2000)]
    return slope(rows), np.percentile(bs, [2.5, 97.5])

nob = [r for r in R if not is_bip_name(r["host"])]
strict = [r for r in nob if not r["host"].startswith("presque")]
for label, rows in [("tous sauf temoin", nob), ("alea+circ+paley", strict), ("avec temoin", R)]:
    for key in ("gamma", "logZ"):
        s, ci = fit(rows, key)
        print(f"pente [{label}] x=(g-1){key}: {s:.3f} IC95 [{ci[0]:.3f},{ci[1]:.3f}] n={len(rows)}")
print("par groupe (tous sauf temoin) : pente gamma, ecart-type residuel gamma / logZ / zero-correction")
for G in groups:
    s = [r for r in nob if (r["N"], r["g"]) == G]
    y = np.array([r["logT"] for r in s]); x = np.array([(G[1] - 1) * r["gamma"] for r in s])
    d1 = np.array([r["D1"] for r in s])
    b = np.polyfit(x, y, 1)[0]
    e2 = [abs(r["e2"]) for r in s]
    se = math.sqrt(np.mean([r["se"] ** 2 for r in s]))
    print(G, f"pente={b:.2f} etendue_prevue={np.ptp(x):.3f} etendue_mesuree={np.ptp(y):.3f} rms(y-x)={np.std(y-x):.4f} "
             f"rms(D1)={np.std(d1):.4f} rms(y)={np.std(y):.4f} se={se:.4f} max|e2|={max(e2):.4f} max(g-1)|e2|={(G[1]-1)*max(e2):.3f}")
print("erreur Theoreme A (iii) (moyenne des 3 hotes alea ; circ ; presque_bip 0.4 ; 0.15 ; temoin)")
for G in groups:
    d = {r["host"]: r for r in R if (r["N"], r["g"]) == G}
    a = [d[f"alea{s}"]["err"] for s in (1, 2, 3)]
    f = lambda k: f"{d[k]['err']:+.4f}" if k in d else "-"
    print(G, f"{np.mean(a):+.4f} rms={np.sqrt(np.mean(np.square(a))):.4f}", f("circ_alea"), f("presque_biparti_0.4"), f("presque_biparti_0.15"), f("biparti_temoin"))

# restriction a ||R|| <= 0.55 (seuil choisi apres coup) et hotes aleatoires seuls
for label, rows in [("alea+circ+paley, ||R||<=0.55", [r for r in strict if r["norm"] <= 0.55]),
                    ("alea seuls", [r for r in R if r["host"].startswith("alea")])]:
    s, ci = fit(rows, "logZ")
    print(f"pente [{label}] x=(g-1)logZ: {s:.3f} IC95 [{ci[0]:.3f},{ci[1]:.3f}] n={len(rows)}")

# trace SVG (matplotlib absent)
def panel(rows, x0, title):
    pts = []
    for k, G in enumerate(groups):
        s_ = [r for r in rows if (r["N"], r["g"]) == G]
        ref = next(r for r in s_ if r["host"] == "alea1")
        pts += [((G[1]-1)*(r["gamma"]-ref["gamma"]), r["logT"]-ref["logT"], k) for r in s_]
    lo = min(min(p[0], p[1]) for p in pts) - .1; hi = max(max(p[0], p[1]) for p in pts) + .1
    X = lambda v: x0 + 50 + 400*(v-lo)/(hi-lo); Y = lambda v: 440 - 400*(v-lo)/(hi-lo)
    col = ["#1f77b4","#ff7f0e","#2ca02c","#d62728","#9467bd","#8c564b","#e377c2","#7f7f7f"]
    o = [f'<rect x="{x0+50}" y="40" width="400" height="400" fill="none" stroke="#000"/>',
         f'<line x1="{X(lo)}" y1="{Y(lo)}" x2="{X(hi)}" y2="{Y(hi)}" stroke="#000" stroke-dasharray="4"/>',
         f'<text x="{x0+250}" y="25" text-anchor="middle">{title}</text>',
         f'<text x="{x0+250}" y="475" text-anchor="middle">prevu (g-1) Delta gamma</text>',
         f'<text transform="translate({x0+12},240) rotate(-90)" text-anchor="middle">mesure Delta log T</text>']
    for v in np.linspace(lo+.05, hi-.05, 5):
        o.append(f'<text x="{X(v)}" y="455" text-anchor="middle">{v:.2f}</text><text x="{x0+47}" y="{Y(v)+4}" text-anchor="end">{v:.2f}</text>')
    o += [f'<circle cx="{X(a):.1f}" cy="{Y(b):.1f}" r="3.5" fill="{col[k]}"/>' for a, b, k in pts]
    o += [f'<text x="{x0+60}" y="{60+14*k}" fill="{col[k]}">N={G[0]} g={G[1]}</text>' for k, G in enumerate(groups)]
    return "".join(o)
open(os.path.join(HERE, "results", "pente.svg"), "w").write('<svg xmlns="http://www.w3.org/2000/svg" width="960" height="490" font-size="11">'
    + panel(nob, 0, "sans temoin biparti") + panel(R, 480, "avec temoin") + "</svg>")
strict = [r for r in R if r["host"].startswith(("alea", "circ", "paley"))]
print("rms D1 centre (alea+circ+paley) :", {G: round(float(np.std([r["D1"] for r in strict if (r["N"], r["g"]) == G])), 4) for G in groups})
print("rms y-x centre (alea+circ+paley) :", {G: round(float(np.std([r["logT"] - (G[1]-1)*r["gamma"] for r in strict if (r["N"], r["g"]) == G])), 4) for G in groups})
