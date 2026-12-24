import math, numpy as np
from field_series import *
for name in ["g_42_21", "g_48_24"]:
    N, g, R = graph(name + ".txt")
    d = predict(R, 3, np.ones((3, 3))); delta = d["total"] - 3 * N / (2 * g)
    print(name, "series", math.exp(delta), "with +213/N^2", math.exp(delta + 213 / N**2))
