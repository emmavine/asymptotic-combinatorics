# Objectif : tirage sequentiel pondere (sans biais) de log T(G), Z(G) exact, gamma.
# Usage : python run_mc.py famille N g nsamples [chunks]   famille = hosts | regular ; graines 1..chunks.
# Sortie ajoutee a results/mc.jsonl. 8 processus en parallele.
import sys, json, concurrent.futures as cf
from common import *
from hosts import *
fam, N, g, n = sys.argv[1], *map(int, sys.argv[2:5])
chunks = int(sys.argv[5]) if len(sys.argv) > 5 else 1
H = group(N, g) if fam == "hosts" else regular_family(N)
jobs = [(k, s) for k in H for s in range(1, chunks + 1)]
t = time.time()
with cf.ThreadPoolExecutor(8) as p:
    res = dict(zip(jobs, p.map(lambda j: run(H[j[0]], "mc", n, 100 * j[1] + N), jobs)))
for name, A in H.items():
    m = np.array([float(res[name, s][0]) for s in range(1, chunks + 1)])
    s = np.array([float(res[name, s][1]) for s in range(1, chunks + 1)])
    mean, se = m.mean(), math.sqrt((s ** 2).sum()) / chunks
    share = max(float(res[name, k][2]) for k in range(1, chunks + 1)) / chunks
    gg = len(A[0]); gam = gamma(A)
    r = dict(fam=fam, N=N, g=gg, host=name, n=n * chunks, logT=math.log(mean), se=se / mean, share=share,
             gamma=gam, norm=norm_R(A), logZ=math.log(float(run(A, "z")[0])),
             err=math.log(mean) - log_formula(N, gg, gam))
    open(os.path.join(HERE, "results", "mc.jsonl"), "a").write(json.dumps(r) + "\n")
    print(f"{N} {gg} {name:22s} err={r['err']:+.4f} se={r['se']:.4f} gam={gam:+.4f} |R|={r['norm']:.3f} maxw={share:.3f}")
print("temps", round(time.time() - t, 1))
