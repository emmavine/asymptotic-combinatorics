# Objectif : comptes exacts (entiers, memoisation) sur hotes non complets, puis controle du tirage pondere.
# Usage : python run_exact.py N g   (sortie ajoutee a results/exact.jsonl). Aucune borne aleatoire hors graines des hotes.
import sys, json, concurrent.futures as cf
from common import *
from hosts import *
N, g = map(int, sys.argv[1:3])
def one(item):
    name, A = item
    ex = int(run(A, "exact", timeout=280)[0].split(".")[0])
    mc = run(A, "mc", 20000, 12345)
    return dict(N=N, g=g, host=name, exact=ex, mc=float(mc[0]), se=float(mc[1]), norm=norm_R(A))
t = time.time()
with cf.ThreadPoolExecutor(8) as p:
    for r in p.map(one, group(N, g).items()):
        z = (r["mc"] - r["exact"]) / r["se"] if r["se"] > 0 else 0
        print(r["host"], r["exact"], f"mc/exact-1={r['mc']/r['exact']-1:+.5f} z={z:+.2f}", flush=True)
        open(os.path.join(HERE, "results", "exact.jsonl"), "a").write(json.dumps(r) + "\n")
print("temps", time.time() - t)
