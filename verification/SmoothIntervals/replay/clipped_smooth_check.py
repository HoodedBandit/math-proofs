"""Exact rational certificate for clipped-smooth.md.

Reuses the arithmetic quadrature in the root three_prime_choices_check.py.
The updated exponents, envelope and clipping are all checked here.
"""

import sys
from fractions import Fraction as Q
from importlib import import_module
from itertools import product
from math import comb
from pathlib import Path

ROOT = next(
    p
    for p in Path(__file__).resolve().parents
    if (p / "three_prime_choices_check.py").is_file()
)
sys.path.insert(0, str(ROOT))
base = import_module("three_prime_choices_check")
first, masses, up = base.first, base.masses, base.up
R, S = base.R, base.S

TH, B, W = 399520, 399519, 49633
ALPHA, SPLIT, PAD = 80000, 148907, 20
D, DP, DS, DT, A = 148917, 125700, 137022, 145222, 12000
V = R - 2 * B
TMAX = TH + W - 50
CUT = V - W - D
for key in (
    "TH",
    "B",
    "W",
    "ALPHA",
    "SPLIT",
    "PAD",
    "D",
    "DP",
    "DS",
    "DT",
    "A",
    "V",
    "TMAX",
):
    setattr(base, key, globals()[key])

TABLE = """
0 2 2 1 1/3 3/2 25/36 43/396
18000 2 2 1 1/3 3/2 9/13 17/156
24500 1944/883 1588/883 705/883 794/2649 1102/883 3850/7947 260/2649
28100 904/409 732/409 323/409 122/409 506/409 616/1227 36/409
30000 16/7 12/7 5/7 2/7 8/7 3/7 0
32000 5/2 3/2 5/8 1/4 7/8 1/4 0
34500 35/13 17/13 7/13 3/13 8/13 1/13 0
37500 20/7 8/7 1/2 3/14 2/7 0 0
40800 3 1 1/2 1/5 0 0 1/30
41500 36/11 10/11 9/22 2/11 0 0 0
43500 7/2 5/6 3/8 1/6 0 0 0
44500 42/11 8/11 1/3 5/33 0 0 0
45200 4 24/35 11/35 1/7 0 0 0
45700 120/29 19/29 26/87 4/29 0 0 0
46200 64/15 28/45 13/45 2/15 0 0 0
46700 135/29 97/174 15/58 7/58 0 0 0
47100 5 1/2 13/54 1/9 0 0 0
47500 11/2 5/12 53/240 1/10 0 0 0
47800 13/2 1/4 7/36 1/12 0 0 0
48200 8 0 31/180 1/15 0 0 0
49000 9 0 37/255 1/17 0 0 0
49200 11 0 1/9 1/21 0 0 0
49400 37/2 0 0 1/24 0 0 0
"""
ROWS = [
    (int(g), *map(Q, row))
    for g, *row in (s.split() for s in TABLE.strip().splitlines())
]


def analytic():
    assert 3 * TH > R and 11 * TH < 5 * R
    assert W + 2 * D + 1 < TH and D + 1 < Q(9 * TH - 3 * R, 4)
    assert 3 * A < DP < DS < DT < D < 2 * DP and D - DS < A
    assert DS - DP < A and W < V - D < V - DP < 2 * W
    assert DT > 3 * A and DS > 2 * A and DS > V - 2 * W > 0
    assert W < ALPHA < D - 1 and D + 600000 < R
    assert 5 * DP + B > R and 4 * DP + B + DS > R
    assert 0 < CUT < ROWS[1][0] and ROWS[0][1] == 2
    m1, m2 = [], []
    for s in [0, 30000, W]:
        beta = Q(2 * B - 5 * max(s, 30000), 3) - PAD
        assert 2 * ALPHA < beta and ALPHA + s < beta < B
        assert B + s < 3 * beta and SPLIT < beta
        assert ALPHA < DP < D < beta
        if s <= 30000:
            assert B + s < 2 * beta
        for tau, j in product([B + s - Q(1, 2), B + s + Q(1, 2)], [0, s + 2]):
            f = R - tau + j
            for y in [ALPHA - Q(1, 2), SPLIT, beta + Q(1, 2)]:
                d, m = y + j, tau - y
                assert m > 0 and 3 * j < 2 * y and f - d > 300000
                if y <= SPLIT:
                    assert 3 * y + j < f
                    m1.extend(
                        -z - 8 * j
                        for z in [
                            -4 * d,
                            f - 2 * m - 2 * d,
                            2 * f - 4 * m - 2 * d,
                            -4 * m - 2 * (f - d),
                        ]
                    )
                if y >= SPLIT:
                    m2.extend(
                        -z - 8 * j
                        for z in [
                            f - 2 * m - 2 * d,
                            j + 3 * y - 2 * m - 2 * d,
                            -2 * d,
                            j + 3 * y - f - 2 * d,
                        ]
                    )
    print("eighth-power margins in ticks", min(m1), min(m2))
    assert min(m1) >= Q(19, 2) and min(m2) >= 4


def envelope():
    count = 0
    for g, c, u, v, t, ell, m, n in ROWS:
        assert min(c, u, v, t, ell, m, n) >= 0
        for e, i in product(range(2), range(8)):
            margin = R - i * DP - B
            if margin < 0:
                continue
            a0 = c * e + u * comb(i, 2) - ell * comb(i, 3) - 2 * e * i
            a1 = v * i - m * comb(i, 2) - e
            a2 = t - n * i
            if margin < DS:
                assert a0 >= 0
            else:
                # Check the minimum on all j>=0 by the sign of the forward difference.
                assert a2 >= 0 and (a2 > 0 or a1 >= 0)
                j = max(0, -(a1 // a2)) if a2 else 0
                assert a1 + j * a2 >= 0 and (j == 0 or a1 + (j - 1) * a2 < 0)
                assert a0 + j * a1 + comb(j, 2) * a2 >= 0
            count += 1
    print("quadratic minima", count)


def margins():
    # All exponents in millionths. At leading order in zeta the constraints
    # are 0<=a<=(D + 1), 100000<=v<=460000, 0<=rho<=a+v-TH.
    # Since v>=TH-a>100000, v=TH-a or 460000 at a vertex.
    slopes, vals = [], []
    for a, b, c in product((0, (D + 1)), (False, True), (False, True)):
        v = 460000 if b else TH - a
        rho = a + v - TH if c else 0
        f = 1000000 - a - v + rho
        r = rho + f - v
        assert f > 390000 and f - a > 240000 and f > 2 * a and 2 * r - 3 * f < -600000

        def exponents(f, r):
            return [
                8 * r - 4 * f + z
                for z in (
                    -4 * a,
                    f - 2 * r - 2 * a,
                    2 * f - 4 * r - 2 * a,
                    -4 * r + 2 * (a - f),
                )
            ]

        orig = exponents(f, r)
        slopes.append([y - x for x, y in zip(orig, exponents(f + 1, r + 2))])
        vals.append(orig)
    assert all(s == [12, 9, 6, 2] for s in slopes), slopes
    maxima = list(map(max, zip(*vals)))
    print("leading powers per million", *maxima)
    print("slopes versus the frequency exponent", *slopes[0])
    assert max(maxima) == -8


def costs():
    gain, vals, tri = masses()
    p, q2, q3, j1, j2 = vals
    q = q2 + q3
    j0 = j1 + j2
    one = two = Q(0)
    three = [Q(0)] * 4
    assert ROWS[0][0] == 0
    for (lo, c, u, v, t, l1, m, n), (hi, *_) in zip(ROWS, ROWS[1:] + [(W,)]):
        assert lo < hi
        one += 2 * c * first(lo, hi)
        two += Q(hi - lo, R) * (u * p * p + 2 * v * p * q + t * (q * q + j0))
        for z, (amount, weight) in enumerate(zip(tri, [l1 / 3, m, n, n])):
            inner = sum(
                max(0, min(hi, TMAX - e) - lo) * mass for e, mass in amount.items()
            )
            three[z] += weight * Q(inner, R * S)
    clip = Q(2 * CUT**2, R * (B + CUT))
    print("in units of 1e-9")
    print("clipping saving lower", int(clip * 10**9))
    one -= clip
    for name, value in zip(
        ["p", "q2", "q3", "J1", "J2", "first", "pairs"], [p, q2, q3, j1, j2, one, two]
    ):
        print(name, "upper", up(value.numerator * 10**9, value.denominator))
    print("main lower", int(gain * 10**9))
    print("triple discounts lower", [int(t * 10**9) for t in three])
    print("surplus without triples", int((gain - one - two) * 10**9))
    left = gain - one - two + sum(three)
    print("surplus with triples lower", int(left * 10**9))
    assert left > Q(6, 1000000)


if __name__ == "__main__":
    analytic()
    margins()
    envelope()
    costs()
