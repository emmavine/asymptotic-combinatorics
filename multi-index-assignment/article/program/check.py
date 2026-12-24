"""Interval-arithmetic check of the few numbers used or quoted in the paper.

No search and no optimisation: each value is one evaluation of a closed formula.

Run:  python check.py            (deterministic, a few seconds)
"""
from mpmath import iv, mpf

iv.prec = 100


def g(x):
    return iv.mpf(1) if x == 1 else 1 + (1 - x) * iv.log(1 - x) / x


def M(q):
    return iv.exp(1 - iv.log(2) - iv.log(q) - g(q) - g(q / 2))


def Psi(k, rho, tau):
    return (1 - iv.log(2) + 2 * iv.log(rho) - iv.log(tau) - g(tau / rho)
            - g(tau / (2 * rho)) + (k - 1) * g(tau))


def small_k(k, bound_c1, bound_c2, bound_N):
    """Schedule 1, 1/4, 1/12, then ratio 1/3 (k = 3, 4)."""
    one = iv.mpf(1)
    quarter, twelfth, q = one / 4, one / 12, one / 3
    first = iv.exp(Psi(k, one, quarter))
    endpoint = iv.exp(k - 2)
    c1 = first if first.a > endpoint.b else endpoint
    assert first.a > endpoint.b or first.b < endpoint.a
    c2 = iv.exp(Psi(k, quarter, twelfth))
    N = M(q) * iv.exp((k - 1) * g(q * twelfth))
    assert c1.b <= mpf(bound_c1) and c2.b <= mpf(bound_c2) and N.b <= mpf(bound_N)
    total = (iv.sqrt(iv.mpf(bound_c1)) + iv.sqrt(iv.mpf(bound_c2))
             + iv.sqrt(iv.mpf(bound_N) * twelfth) / (1 - iv.sqrt(q))) ** 2
    excess = total - endpoint
    print("k=%d: c1<=%s c2<=%s N<=%s  U<=%.5f  U-e^(k-2)<=%.5f"
          % (k, bound_c1, bound_c2, bound_N, float(total.b) + 5e-6,
             float(excess.b) + 5e-6))
    return excess


def lower(k, cells=4000, n=200):
    """Lower bound for l_k (midpoint rule, the integrand a is convex)."""
    import math

    def value(u):
        beta = math.exp(u)
        s = sum(math.log(math.expm1(t) / t)
                for t in ((j + 0.5) * beta / n for j in range(n)))
        return (k - 1 + u + s / n) / beta

    lo, hi = -(k - 2) - 1.5, -(k - 2) + 1.5
    r = (math.sqrt(5) - 1) / 2
    for _ in range(60):
        c, d = hi - r * (hi - lo), lo + r * (hi - lo)
        if value(c) > value(d):
            hi = d
        else:
            lo = c
    beta = iv.mpf(mpf(math.exp((lo + hi) / 2)))   # any beta > 0 is valid
    width = beta / cells
    integral = iv.mpf(0)
    for j in range(cells):
        t = (j + iv.mpf("0.5")) * width
        integral += iv.log((iv.exp(t) - 1) / t)
    return (k - 1 + iv.log(beta) + integral * width / beta) / beta


if __name__ == "__main__":
    assert small_k(3, "5.8406", "0.8416", "3.1774").b < 18
    assert small_k(4, "7.3891", "0.8784", "3.2223").b < 16.45

    one = iv.mpf(1)
    m4 = M(one / 4)
    assert m4.b < 4.442
    theta5 = 2 * iv.exp(-3)
    assert (3 * theta5).b < (iv.log(4) - 1).a
    assert (4 * iv.mpf("4.91") * theta5 + 4 * iv.sqrt(2 * iv.mpf("4.91"))).b < 14.5
    assert (m4 * iv.exp(4 * theta5 / 4)).b < 4.91
    theta8 = iv.mpf("1.05") * iv.e / 2 * iv.exp(-6)
    assert (6 * theta8).b < iv.log(iv.mpf("1.05")).a
    assert (m4 * iv.exp(7 * theta8 / 4)).b < 4.47
    a = iv.mpf("1.05") * iv.e / 2
    excess = 4 * iv.sqrt(iv.mpf("4.47") * a) + 4 * iv.mpf("4.47") * theta8
    assert excess.b < 10.3
    large = iv.sqrt(2 * iv.e * M(iv.mpf("0.318"))) / (1 - iv.sqrt(iv.mpf("0.318")))
    assert large.b < 9.7
    print("k>=5: excess < 14.5;  k>=8: excess <= %.4f;  large k: %.4f"
          % (float(excess.b) + 5e-5, float(large.b) + 5e-5))

    for k in range(3, 8):
        v = lower(k)
        print("k=%d  l_k >= %.5f" % (k, float(v.a) - 5e-6))
