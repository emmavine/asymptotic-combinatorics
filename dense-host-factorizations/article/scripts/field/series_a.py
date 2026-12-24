import numpy as np, math, glob
from field_series import *
for p in (0.5, 0.8):
    f8, th, r4, r3u = limit_coeff(p)
    print("p", p, "fig8", f8, "theta", th, "ring4", r4, "ring3 per unit N.trR3", r3u)
for name in ["g_18_9", "g_24_12", "g_30_15", "g_36_18", "g_80_40", "g_160_80", "g_320_160",
             "g_18_14", "g_24_19", "g_30_24", "g_36_29", "g_80_64", "g_160_128"]:
    N, g, R = graph(name + ".txt")
    y = np.ones((3, 3)); d = predict(R, 3, y)
    lead = 3 / (2 * g / N); delta = d["total"] - lead
    print(f"{name}: N*trR3={N*np.trace(R@R@R):.3f}  N*trR4={N*np.trace(np.linalg.matrix_power(R,4)):.3f}  "
          f"N*Delta={N*delta:.3f}  ratio_pred={math.exp(delta):.4f}  fig8={N*d['fig8']:.3f} theta={N*d['theta']:.3f} dumb={N*d['dumb']:.2e}")
