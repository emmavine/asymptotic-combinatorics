"""Numerical evaluation of the cavity predictions quoted in the paper.

This is NOT part of any proof.  It solves, on a grid, the replica-symmetric
cavity equation of the k-index assignment problem at finite inverse
temperature beta, evaluates the free energy, and maximises -Psi(beta)/beta
over beta (the "frozen" prescription of statistical physics).

Unknown: the law of a positive variable R.  With W = log(1/R),
    1/R  =  sum over a Poisson process of points a >= 0 of
            exp(-beta a) R_1 ... R_{k-1},
equivalently the law of S = 1/R is a fixed point of S -> exp(-beta tau)(S + P),
tau ~ Exp(1), P = R_1...R_{k-1}.  The law of log S is kept as masses on a grid.

Usage:  python cavity.py          (deterministic, a few minutes at most)
"""
import math
import time

import numpy as np

LOW, HIGH = -3.0, 4.0                  # range of W
STEPS = (0.012, 0.008, 0.006)          # grid steps; extrapolation in h^2
BETAS = {3: (0.39, 0.41, 0.43), 4: (0.130, 0.137, 0.144),
         5: (0.047, 0.050, 0.053)}


def sum_law(p, m):
    """Law of the sum of m independent copies, on the grid starting at m*LOW."""
    q = p.copy()
    for _ in range(m - 1):
        size = len(q) + len(p) - 1
        length = 1 << size.bit_length()
        q = np.fft.irfft(np.fft.rfft(q, length) * np.fft.rfft(p, length),
                         length)[:size]
        q = np.maximum(q, 0)
    return q / q.sum()


def solve(k, beta, h):
    """Fixed point: masses of W = log S on the grid LOW + h * j."""
    n = int(round((HIGH - LOW) / h)) + 1
    w = LOW + h * np.arange(n)
    # thresholds t[i, j]: Y <= t means exp(w_i) + exp(Y) <= exp(edge_j)
    diff = np.exp(w + h / 2)[None, :] - np.exp(w)[:, None]
    with np.errstate(divide="ignore", invalid="ignore"):
        t = np.where(diff > 0, np.log(np.where(diff > 0, diff, 1)), -np.inf)
    finite = np.isfinite(t)
    t = np.where(finite, t, 0)

    def kernel(p):
        # Y = -(W_1 + ... + W_{k-1})
        s = sum_law(p, k - 1)
        cdf = np.concatenate([[0], np.cumsum(s)])
        xs = (k - 1) * LOW - h / 2 + h * np.arange(len(s) + 1)
        return np.where(finite, 1 - np.interp(-t, xs, cdf), 0.0)

    # law of -beta*tau, discretised with its mean preserved
    x = h * np.arange(int(40 * beta / h) + 5)

    def ramp(u):
        return np.where(u > 0, u - (1 - np.exp(-u / beta)) * beta, 0.0)

    decay = (ramp(x + h) - 2 * ramp(x) + ramp(x - h)) / h

    def step(source, matrix):
        cdf = source @ matrix
        cdf[-1] = 1
        z = np.maximum(np.diff(np.concatenate([[0], cdf])), 0)
        r = np.convolve(z[::-1], decay)[:n][::-1]
        r[0] += max(0, 1 - r.sum())
        return r / r.sum()

    def shift(p, amount):
        a = amount / h
        i = math.floor(a)
        frac = a - i
        r = np.zeros(n)
        for offset, weight in ((i, 1 - frac), (i + 1, frac)):
            if offset >= 0:
                r[offset:] += weight * p[:n - offset]
            else:
                r[:offset] += weight * p[-offset:]
        return r / r.sum()

    width = max(0.6 * math.sqrt(beta), 3 * h)
    p = np.exp(-0.5 * ((w - math.log(1 / beta) / k) / width) ** 2)
    p /= p.sum()
    for iteration in range(4000):
        matrix = kernel(p)
        new = step(p, matrix)
        for _ in range(int(2 / beta)):
            new = step(new, matrix)
        # remove the neutral mode (global change of scale)
        new = shift(new, -(k - 1) / k * (float(new @ w) - float(p @ w)))
        distance = np.abs(np.cumsum(new) - np.cumsum(p)).max()
        p = new
        if distance < 1e-10:
            return w, p
    raise RuntimeError("no convergence")


def minus_dilog(values):
    """-Li_2(-P)."""
    g = np.linspace(0, 1, 200001)
    f = np.ones_like(g)
    f[1:] = np.log1p(g[1:]) / g[1:]
    table = np.concatenate([[0], np.cumsum((f[1:] + f[:-1]) / 2) * (g[1] - g[0])])
    q = np.where(values > 1, 1 / values, values)
    v = np.interp(q, g, table)
    return np.where(values > 1,
                    math.pi ** 2 / 6 + 0.5 * np.log(values) ** 2 - v, v)


def value(k, beta, h):
    """-Psi(beta) / beta."""
    w, p = solve(k, beta, h)
    s = sum_law(p, k)
    product = np.exp(-(k * w[0] + h * np.arange(len(s))))
    edge = float(s @ minus_dilog(product)) / beta
    return -(k * float(p @ w) - (k - 1) * edge) / beta


def vertex(xs, ys):
    """Vertex of the parabola through three points."""
    a, b, c = np.polyfit(xs, ys, 2)
    return -b / (2 * a), c - b * b / (4 * a)


if __name__ == "__main__":
    for k, betas in BETAS.items():
        start = time.time()
        maxima = []
        for h in STEPS:
            beta, best = vertex(betas, [value(k, x, h) for x in betas])
            maxima.append(best)
            print("k=%d  h=%.3f  beta=%.4f  max=%.5f" % (k, h, beta, best),
                  flush=True)
        slope, limit = np.polyfit(np.array(STEPS) ** 2, maxima, 1)
        print("k=%d  extrapolated %.4f" % (k, limit), flush=True)
        if k <= 4:                     # sensitivity to the range of the grid
            LOW, HIGH = -4.0, 5.0
            wide = value(k, beta, STEPS[1])
            LOW, HIGH = -3.0, 4.0
            print("k=%d  range [-4, 5]: %.4f, range [-3, 4]: %.4f"
                  % (k, wide, value(k, beta, STEPS[1])), flush=True)
