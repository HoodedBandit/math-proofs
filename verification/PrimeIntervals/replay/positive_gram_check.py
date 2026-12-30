"""Finite checks for positive-gram. The analytic proof remains separate."""

from fractions import Fraction as F
from itertools import product
from math import gcd


def bounds():
    a = b = F("2.1581")
    c, r, u, v, tau, x, q0, beta = map(
        F, ["2.1582", "1.0001", ".2115", ".2104", ".106", ".395", ".3576", "1.5269"]
    )
    diagonal = beta + 2 * (b + q0)
    same = max(b + r + q0 + 2 * beta - F(".2113"), b + r + 2 * q0 + beta + 3 * a / 8)
    off_diagonal = (2 * a + u) * (1 - x) - 2 * v + 2 * tau + b + q0 + beta
    assert diagonal == F("6.5583") and same == F("6.3583")
    assert off_diagonal == F("6.5730585") > max(diagonal, same)
    assert 2 * F(".401") < 1
    alpha = 2 * F("6.367") - u - off_diagonal - c
    assert alpha == F("3.7912415") > F("3.791") > 1 + 2 * r
    mu = 2 * F("3.791") - 2 * c - a
    assert mu == F("1.1075") > r
    print("diagonal, same-prime, full-list exponents", diagonal, same, off_diagonal)
    print("overlap lower exponent", alpha, "plane multiplicity lower exponent", mu)


def norm(z):
    return z.real**2 + z.imag**2


def gram():
    primes = [13, 17, 29, 37]
    # One common anchor for each unordered pair.
    support = {p: {tuple(sorted([p, r])) for r in primes if p != r} for p in primes}
    support[13].remove((13, 37))
    for p, r in product(primes, repeat=2):
        if p != r:
            assert len(support[p] & support[r]) <= 1
    anchors = set.union(*support.values())
    chars = []
    for p in primes:
        root = next(
            g for g in range(2, p) if len({pow(g, a, p) for a in range(p - 1)}) == p - 1
        )
        for b in [1, 2, 3]:
            vals = {pow(root, a, p): [1, 1j, -1, -1j][b * a % 4] for a in range(p - 1)}
            chars.append((p, {n: vals[n % p] for n in range(-12, 13) if n}))
    checked = 0
    for N in [2, 7, 12]:
        indices = [n for n in range(-N, N + 1) if n]
        for h in range(1, N + 1):
            pairs = [
                (k, ell) for k, ell in product(indices, repeat=2) if (k - ell) % h == 0
            ]

            def kernel(rows):
                return sum(
                    norm(sum(ch[k] * ch[ell].conjugate() for p, ch in rows))
                    for k, ell in pairs
                )

            direct = sum(
                kernel([(p, ch) for p, ch in chars if y in support[p]]) for y in anchors
            )
            via_anchors = whole = same = 0

            for (p, ch), (r, xi) in product(chars, repeat=2):
                dot = sum(
                    norm(sum(ch[k] * xi[k].conjugate() for k in indices if k % h == i))
                    for i in range(h)
                )
                via_anchors += dot * len(support[p] & support[r])
                whole += dot
                same += (p == r) * dot
            assert direct == via_anchors <= whole + 3 * same
            assert whole == kernel(chars)
            reduced = 2 * N * len(chars) ** 2
            for k, ell in pairs:
                if k == ell:
                    continue
                g = gcd(k, ell)
                g0 = gcd(g, h)
                q = h // g0
                m, n = abs(k // g), abs(ell // g)
                assert 2 * max(m, n) >= q
                assert gcd(m * n, q) == 1
                assert (k // g - ell // g) % q == 0
                reduced += norm(
                    sum(ch[k // g] * ch[ell // g].conjugate() for p, ch in chars)
                )
            assert whole == reduced
            checked += 1
    print("exact small Gaussian-integer character and sign checks", checked)


if __name__ == "__main__":
    bounds()
    gram()
