"""Rational margins and finite exact identities for stride-gram.md."""

from collections import Counter, defaultdict
from fractions import Fraction as F
from functools import lru_cache
from itertools import product
from math import gcd


def margins():
    lo, hi = F("3.68634"), F("3.68636")
    bmin, bmax = 4 - hi / 2, 4 - lo / 2
    kmin, kmax = 3 * lo / 2 - 5, 3 * hi / 2 - 5
    umin, umax = 5 * lo / 2 - 9, 5 * hi / 2 - 9
    ymin, ymax = 2 * bmin + umin, 2 * bmax + umax
    xmin, xmax = (4 - hi - umax / 2) / kmax, (4 - lo - umin / 2) / kmin
    mmin, mmax = 2 * bmin - ymax * xmax, 2 * bmax - ymin * xmin
    lmin, lmax = 5 * kmin, 5 * kmax
    assert lmin > 2 + kmax and F("2.647") < lmin <= lmax < F("2.648")
    assert F(".388") < xmin <= xmax < F(".389")
    assert F("2.553") < mmin <= mmax < F("2.555")
    assert F(".2158") < umin <= umax < F(".216")
    assert F("1.529") < 1 + kmin <= 1 + kmax < F("1.53")
    t = F("1.8")
    assert (ymin / 2 - t) * xmin - umax / 2 > F(".071")
    assert mmin - (2 * bmax - t) > F(".039")
    assert mmin - (lmax - umin) > F(".12")
    assert (1 - 2 * xmax) * umin > F(".047")
    assert F(2, 5) * (bmin - 2) > F(".0627")
    assert 2 * mmax + 1 + kmax < F("6.640")
    assert umin + F("7.5") - bmax / 2 > F("6.637")
    assert max(
        1 + mmax + 2 * (1 + kmax) - umin, 1 + 2 * mmax - bmin + 1 + kmax + 3 * bmax / 8
    ) < F("6.43")
    print("One-pair minimum gain margin", (ymin / 2 - t) * xmin - umax / 2)
    print("Gram minimum saving", F(2, 5) * (bmin - 2))


@lru_cache
def characters(q):
    # The units modulo each divisor of 12 have exponent at most two.
    units = [x for x in range(q) if gcd(x, q) == 1]
    out = []
    for values in product((-1, 1), repeat=len(units)):
        f = defaultdict(int, zip(units, values))
        if all(f[i] * f[j] == f[i * j % q] for i, j in product(units, repeat=2)):
            out.append(f)
    assert len(out) == len(units)
    return out


@lru_cache
def chi(x, p):
    k = pow(x, (p - 1) // 2, p)
    return k if k < 2 else -1


def power(A, B, i, j):
    z = Counter({1: 1})
    for index in range(i + j):
        w = Counter()
        for a, c in z.items():
            for b in A if index < i else B:
                w[a * b] += c
        z = w
    return z


primes = (13, 17, 29, 37)
edges = ((13, 17), (17, 13), (17, 29), (29, 17))


def moment(P, q):
    value = 0
    for p, r in product(primes, repeat=2):
        for psi in characters(q):
            value += (
                sum(c * chi(x, p) * chi(x, r) * psi[x % q] for x, c in P.items()) ** 2
            )
    directly = 0
    grouped = 0
    for (x, c), (y, d) in product(P.items(), repeat=2):
        if (x - y) % q:
            continue
        assert gcd(x * y, q) == 1
        g = gcd(x, y)
        directly += c * d * sum(chi(x, p) * chi(y, p) for p in primes) ** 2
        grouped += (
            c * d * sum(chi(x // g, p) * chi(y // g, p) for p in primes if g % p) ** 2
        )
    assert directly == grouped and directly * len(characters(q)) == value
    return directly


def finite(h):
    A = range(1, 5)
    B = range(1, 4)
    records = defaultdict(list)
    for i, j, sgn in product(A, B, (-1, 1)):
        a = gcd(i, h)
        b = gcd(j, h // a)
        assert gcd(i * j, h) == a * b
        records[a, b, sgn].append((i, j))
    residue_cost = 0
    split_cost = 0
    for p, r in edges:
        counts = Counter()
        for (a, b, sgn), pairs in records.items():
            local = Counter()
            for i, j in pairs:
                x = sgn * i * j
                local[x % h] += chi(x, p) * chi(x, r)
            counts.update(local)
            split_cost += sum(u**2 for u in local.values())
        residue_cost += sum(u**2 for u in counts.values())
    assert residue_cost <= len(records) * split_cost
    orthogonality = 0
    for (a, b, _sgn), pairs in records.items():
        q = h // (a * b)
        left = [i // a for i in A if gcd(i, h) == a]
        right = [j // b for j in B if gcd(j, h // a) == b]
        assert pairs == [(a * i, b * j) for i, j in product(left, right)]
        value = 0
        for p, r in edges:
            for psi in characters(q):
                S = sum(chi(x, p) * chi(x, r) * psi[x % q] for x in left)
                T = sum(chi(x, p) * chi(x, r) * psi[x % q] for x in right)
                value += S * S * T * T
        avg = F(value, len(characters(q)))
        orthogonality += avg
        m1 = moment(power(left, right, 1, 2), q)
        P = power(left, right, 5, 0)
        assert all(gcd(x, p) == 1 for p in primes for x in P)
        m2 = moment(P, q)
        assert avg**10 <= m1**5 * m2 * len(edges) ** 4
    assert orthogonality == split_cost
    moment({n: 1 + (n % 4) for n in range(1, 81) if gcd(n, h) == 1}, h)
    print("modulus", h, "original cost", residue_cost, "split cost", split_cost)


if __name__ == "__main__":
    margins()
    for modulus in (1, 2, 3, 4, 6, 12):
        finite(modulus)
