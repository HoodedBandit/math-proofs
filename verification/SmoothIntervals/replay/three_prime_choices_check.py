"""Exact bounds in three-prime-choices.md. All calculations are rational."""

from collections import defaultdict
from fractions import Fraction as Q
from itertools import combinations, permutations, product
from math import comb, lcm, prod

from fraction_sieve_check import ln, S, up

R = 1_000_000
TH, B, W = 399600, 399590, 49680
ALPHA, SPLIT, PAD = 80000, 149060, 20
D, DP, DS, DT, A = 149095, 125700, 137200, 145400, 12000
V = R - 2 * B
TMAX = TH + W - 50

# Columns g, c, u, v, t, l, m, n. All integral g entries have units of 10^-6.
TABLE = """
0 2 2 1 1/3 6/5 1/3 1/18
28100 16/7 12/7 5/7 2/7 36/35 41/105 0
33500 5/2 3/2 5/8 1/4 7/8 1/4 0
35600 35/13 17/13 7/13 3/13 8/13 1/13 0
38900 20/7 8/7 1/2 3/14 2/7 0 0
40800 3 1 1/2 1/5 0 0 1/30
42200 36/11 10/11 9/22 2/11 0 0 0
44500 11/3 7/9 22/63 10/63 0 0 0
45700 4 24/35 11/35 1/7 0 0 0
46700 9/2 7/12 13/48 1/8 0 0 0
47500 100/19 26/57 13/57 2/19 0 0 0
48200 13/2 11/30 7/40 1/12 0 0 0
48800 8 0 31/180 1/15 0 0 0
49200 9 0 37/255 1/17 0 0 0
49500 14 0 0 1/15 0 0 0
"""
ROWS = [(int(g), *map(Q, row)) for g, *row in (s.split() for s in TABLE.strip().splitlines())]


def analytic():
    assert 3 * TH > R and 11 * TH < 5 * R
    assert W + 2 * D + 1 < TH and D + 1 < Q(9 * TH - 3 * R, 4)
    assert 3 * A < DP < DS < DT < D < 2 * DP and D - DS < A
    assert DS - DP < A and W < V - D < V - DP < 2 * W
    assert DT > 3 * A and DS > 2 * A and DS > V - 2 * W > 0
    assert W < ALPHA < D - 1 and D + 600000 < R
    assert (R // DP) == 7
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
    assert min(m1) >= Q(69, 2) and min(m2) >= 28


def envelope():
    count = 0
    for g, c, u, v, t, ell, m, n in ROWS:
        assert min(c, u, v, t, ell, m, n) >= 0
        for e, i in product(range(2), range(8)):
            margin = R - i * DP - e * B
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


def overlaps():
    # Synthetic exponent ticks attached to distinct labels, with
    # prime denominators as sample weights. Check the ordered cross terms
    # before passing to the continuous limit and dropping diagonals.
    labels = (5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79)
    x = dict(
        zip(
            labels,
            (13, 17, 20, 24, 29, 35, 40, 47, 50, 54, 57, 61, 73, 88, 99, 102, 111, 117, 122, 25),
        )
    )

    def allowed(a):
        return (DS if len(a) == 2 else DT) <= 1000 * sum(x[t] for t in a) <= D

    rows = [frozenset(a) for k in (2, 3) for a in combinations(labels, k) if allowed(a)]
    assert all(A <= 1000 * v < DP for v in x.values())
    actual = defaultdict(Q)
    expected = defaultdict(Q)
    for u, v in permutations(rows, 2):
        assert not u < v
        actual[len(u & v), len(u), len(v)] += Q(1, lcm(prod(u), prod(v)))
    for k in (0, 1, 2):
        for shared in combinations(labels, k):
            for i in (2, 3):
                for j in (2, 3):
                    if k >= min(i, j):
                        continue
                    tail = set(labels).difference(shared)
                    a = [f for f in combinations(sorted(tail), i - k) if allowed(shared + f)]
                    b = [f for f in combinations(sorted(tail), j - k) if allowed(shared + f)]
                    for f, g in product(a, b):
                        if set(f).isdisjoint(g):
                            expected[k, i, j] += Q(1, prod(shared) * prod(f) * prod(g))
    assert actual == expected and len(actual) == 9
    print("overlap model", len(rows), "divisors", len(actual), "ordered types")


def bins(lo, hi, step):
    for x in range(lo, hi, step):
        yield x, min(x + step, hi)


def first(lo, hi):
    # Main part int log(1+(w-g)/b) dg by the odd Taylor upper bound.
    x, y = Q(W - lo, B), Q(W - hi, B)
    s1 = Q(B, R) * sum(
        (-1) ** (k - 1) * (x ** (k + 1) - y ** (k + 1)) / (k * (k + 1)) for k in range(1, 8)
    )
    extra = 0
    for g, h in bins(lo, hi, 80):
        for s, z in bins(max(30000, g), W, 80):
            beta = 2 * B - 5 * z - 3 * PAD  # triple
            k = 3 * (B + z - g)
            if k > 2 * beta:
                extra += up((z - s) * (h - g) * ln(k - beta, beta)[1], (B + max(0, s - h)))
    return s1 + Q(extra, S * R)


def convolution(a, b):
    # Measures in units 1/S. Round the masses down after each product
    # and atoms up in location.
    ans = defaultdict(int)
    for x, p in a.items():
        for y, q in b.items():
            ans[x + y] += p * q // S
    return ans


def cumulative(weights):
    out = [0]
    for w in weights:
        out.append(out[-1] + w)
    return out


def portion(m, x, y):
    # m[0] is zero, m[i] ends the cell [i-1,i].
    if x >= y:
        return 0
    return m[min(len(m) - 1, max(0, y))] - m[min(len(m) - 1, max(0, x))]


def atom(t):
    return up(t, 100) * 100


def masses():
    # Mesh 10^-6. For dr/r use the midpoint lower and trapezoid upper rules.
    low = cumulative(2 * S // (2 * x + 1) if A <= x < DP else 0 for x in range(DP + 1))
    high = cumulative(
        up(S * (2 * x + 1), 2 * x * (x + 1)) if A <= x < DP else 0 for x in range(DP + 1)
    )
    # sigma = mu * mu /2 for the small-prime measure mu, up to D.
    slow = [0] * (2 * A)
    shigh = [0] * (2 * A)
    for x in range(2 * A, D):
        r = max(A, x - DP)
        t = max(A, x + 1 - DP)
        # density log((v-max(A,v-DP))/max(A,v-DP))/v
        # bound the top v-max(A,v-DP)=min(DP,v-A) using monotonicity.
        slow.append(portion(low, t, min(DP, x - A)) // (x + 1))
        shigh.append(up(portion(high, r, min(DP, x + 1 - A)), x))
    low2, high2 = cumulative(slow), cumulative(shigh)
    p = ln(D, DP)[1]
    q2 = portion(high2, DS, D)
    q3 = j1 = j2 = 0
    # The prime contribution to A is exact up to the p enclosure.
    loss = V - 2 * W
    main = 2 * ((D - DP) * S - loss * p)
    prime, row, shared = defaultdict(int), defaultdict(int), defaultdict(int)
    for x, y in bins(DP, D, 100):
        prime[y] += ln(y, x)[0]
    for x in range(DS, D):
        main += slow[x] * (x - loss)
        row[atom(x + 1)] += slow[x]
    for x in range(2 * A, D - A):
        lo = portion(low, DT - x, D - x - 1)
        hi = portion(high, DT - x - 1, D - x)
        # x is the common sum of two small factors, in [x,x+1].
        j2 += up(shigh[x] * hi**2, S * S)
        shared[atom(2 * D - x)] += slow[x] * lo**2 // (S * S)
        row[D] += slow[x] * lo // (3 * S)
        q3 += up(shigh[x] * hi, 3 * S)
        main += slow[x] * max(0, min(DP, D - x - 1) - max(A, DT - x))
    main -= loss * q3
    for x in range(A, DP):
        lo = portion(low, DS - x, D - x - 1) + portion(low2, DT - x, D - x - 1)
        hi = portion(high, DS - x - 1, D - x) + portion(high2, DT - x - 1, D - x)
        j1 += up((high[x + 1] - high[x]) * hi**2, S * S)
        shared[atom(2 * D - x)] += (low[x + 1] - low[x]) * lo**2 // (S * S)
    pp = convolution(prime, prime)
    tri = [
        convolution(pp, prime),
        convolution(pp, row),
        convolution(convolution(prime, row), row),
        convolution(prime, shared),
    ]
    return Q(main, R * S), [Q(u, S) for u in (p, q2, q3, j1, j2)], tri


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
            inner = sum(max(0, min(hi, TMAX - e) - lo) * mass for e, mass in amount.items())
            three[z] += weight * Q(inner, R * S)
    print("in units of 1e-9")
    for name, value in zip(
        ["p", "q2", "q3", "J1", "J2", "first", "pairs"], [p, q2, q3, j1, j2, one, two]
    ):
        print(name, "upper", up(value.numerator * 10**9, value.denominator))
    print("main lower", int(gain * 10**9))
    print("triple discounts lower", [int(t * 10**9) for t in three])
    print("surplus without triples", int((gain - one - two) * 10**9))
    left = gain - one - two + sum(three)
    print("surplus with triples lower", int(left * 10**9))
    assert left > Q(33, 1000000)


if __name__ == "__main__":
    analytic()
    envelope()
    overlaps()
    costs()
