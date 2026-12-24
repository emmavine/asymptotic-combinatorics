# Objectif : decroissance de l'erreur : 24 hotes reguliers aleatoires (graines 1..24) par N, g=N/2 ; erreur du Theoreme A (iii) et decroissance.
# Usage : python run_many.py N nsamples  -> results/many.jsonl ; graine de tirage 900+N+graine_hote. Date : 2026-12-24.
import sys, json, concurrent.futures as cf
from common import *
N, n = map(int, sys.argv[1:3]); g = N // 2
def one(s):
    A = random_regular(N, g, s)
    r = run(A, "mc", n, 900 + N + s)
    m, se, gam = float(r[0]), float(r[1]), gamma(A)
    return dict(N=N, g=g, seed=s, err=math.log(m) - log_formula(N, g, gam), se=se / m, gamma=gam,
                D1=math.log(m) - (g - 1) * math.log(float(run(A, "z")[0])), norm=norm_R(A))
t = time.time()
with cf.ThreadPoolExecutor(8) as p:
    rows = list(p.map(one, range(1, 25)))
open(os.path.join(HERE, "results", "many.jsonl"), "a").writelines(json.dumps(r) + "\n" for r in rows)
e = np.array([r["err"] for r in rows]); se2 = np.mean([r["se"] ** 2 for r in rows])
print(f"N={N} moyenne={e.mean():+.4f} ecart_type={e.std(ddof=1):.4f} rms={np.sqrt(np.mean(e*e)):.4f} rms_corrige={math.sqrt(max(np.mean(e*e)-se2,0)):.4f} "
      f"bruit={math.sqrt(se2):.4f} max={np.abs(e).max():.4f} std_D1={np.std([r['D1'] for r in rows], ddof=1):.4f} temps={time.time()-t:.0f}s")
