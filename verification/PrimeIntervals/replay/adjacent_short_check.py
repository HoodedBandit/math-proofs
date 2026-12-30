"""Exact inequalities and finite character identities for adjacent-short.md."""

from fractions import Fraction as Q
from itertools import product
from math import gcd
from pathlib import Path
import runpy


def bounds():
    low, high = Q("3.68796"), Q("3.68812")
    L, cut = Q(".255"), Q("1.8")

    def parameters(w):
        a = 4 - w / 2
        k = w - a - 1
        u = 5 * w / 2 - 9
        Y = 2 * a + u
        x = (4 - w - u / 2) / k
        M = 2 * a - Y * x
        G = u + Q("7.5") - a / 2
        return a, k, u, Y, x, M, G - (2 * M + 1 + k - (a - 2) / 2)

    amax, kmin, umin, Ymin, xmax, Mmin, _ = parameters(low)
    _, kmax, umax, _, xmin, _, margin = parameters(high)
    assert 0 < xmin <= xmax < Q(".5")
    assert -1 - Q("1.5") * xmax + Ymin * (Q("2.25") + Q("1.5") * xmin) / kmax > 15
    assert umax < L < kmin
    assert 2 * (1 + kmax) - L <= Q("2.80936") < Q("2.8102") < umin + Mmin
    second = Mmin - (amax - 2) - max(2 * amax - 9 * umin, 18 * L - 10 * umin)
    assert second > Q(".043")
    assert umax < cut < 2 * (1 + kmin) - L
    assert (Ymin / 2 - cut) * xmin > umax / 2
    assert 2 * amax - cut < Mmin
    assert margin > Q(".00032")
    print("Restricted product margin", second)
    print("Geometric margin", margin)


def finite(module, h):
    primes, edges = module["primes"], module["edges"]
    chi, characters = module["chi"], module["characters"]
    left, mid, right = [
        [x for x in range(1, n + 1) if gcd(x, h) == 1] for n in (9, 4, 5)
    ]
    total = first = second = 0
    residual = ninth = 0
    for p, r in product(primes, repeat=2):
        W = sum(
            chi(i, p) * chi(j, p) * chi(i, r) * chi(j, r)
            for i, j in product(left, repeat=2)
            if i != j and (i - j) % h == 0
        )
        ninth += W**18
        if (p, r) in edges:
            residual += abs(W)
        Wcheck = 0
        for psi in characters(h):
            a, b, c = [
                sum(chi(x, p) * chi(x, r) * psi[x % h] for x in block)
                for block in (left, mid, right)
            ]
            first += a * a * b**4 * c**4
            Wcheck += a * a
            if (p, r) in edges:
                second += a * a
                total += a * a * b * b * c * c
        assert Wcheck == len(characters(h)) * (W + len(left))
    assert total**2 <= first * second
    assert residual**18 <= len(edges) ** 17 * ninth
    print(
        "h", h, "Cauchy gap", first * second - total**2, "absolute residual", residual
    )


if __name__ == "__main__":
    bounds()
    module = runpy.run_path(str(Path(__file__).with_name("stride_gram_check.py")))
    for q in (1, 2, 3, 4, 6, 12):
        finite(module, q)
