"""Small exact checks of the combinatorics in eligible-paths.md.

Synthetic classes, not a counterexample search. The growth conditions on
parameters and the analytic estimates are outside this finite check.
"""

from collections import Counter, defaultdict
from fractions import Fraction as F
from random import Random


def records_for(primes, classes):
    marked = set()
    tests = Counter()
    path_tests = Counter()
    duplicate = 0
    for v in primes:
        bins = defaultdict(list)
        for y in classes[v]:
            for x in classes[v]:
                if x >= y:
                    continue
                for c in (2, 3, 4, 5):
                    if (y - x) % (c * v) == 0:
                        bins[y, (y - x) // (c * v)].append((x, c))
        for (y, scale), group in bins.items():
            if len(group) < 2:
                continue
            for (x, c), (q, a) in zip(group, group[1:] + group[:1]):
                assert q != x and a != c
                assert y - x == c * v * scale and y - q == a * v * scale
                assert a * (x - q) == (a - c) * (y - q)
                if (y, v, q) in marked:
                    duplicate += 1
                marked.add((y, v, q))
                for p in primes:
                    if p != v and q in classes[p]:
                        assert x not in classes[p] and y not in classes[p]
                        tests[y, p] += 1
                        path_tests[y, v, q, p] += 1
    counts = Counter()
    recovered = Counter()
    offsets = defaultdict(set)
    for y, v, q in marked:
        offsets[q, v].add((y - q) // v)
        for p in primes:
            if p != v and q in classes[p]:
                counts[y, p] += 1
                recovered[y, v, q, p] += 1
    assert set(recovered) == set(path_tests)
    assert all(tests[key] >= n for key, n in counts.items())
    unrolled = Counter()
    for p in primes:
        for q in classes[p]:
            for v in primes:
                if v == p:
                    continue
                for k in offsets[q, v]:
                    y = q + k * v
                    assert y in classes[v] and q in classes[v]
                    unrolled[y, p] += 1
    assert unrolled == counts
    assert duplicate and max(counts.values()) >= 2
    return tests, counts, offsets, duplicate


def check_weight(tests, counts, width, primes):
    # Use integer n in place of n*, clipping before normalization.
    mass = sum(n * n for n in counts.values())
    for cap in (1, 2, 3):
        weights = {key: min(n, cap) for key, n in counts.items()}
        for keep in (primes, primes[:-2]):
            norm = sum(g * g for (_, p), g in weights.items() if p in keep)
            assert norm
            measured = sum(
                tests[key] * g for key, g in weights.items() if key[1] in keep
            )
            direct = sum(
                counts[key] * g for key, g in weights.items() if key[1] in keep
            )
            assert measured >= direct >= norm
            sample_size = (width + 1) * len(primes)
            a0 = F(norm, sample_size)
            assert F(measured**2, 1) / a0 >= sample_size**2 * a0
            assert (
                sum(F(g * g, 1) / a0 for (_, p), g in weights.items() if p in keep)
                == sample_size
            )
            assert sum(min(n, cap) ** 2 for n in counts.values()) <= mass
            assert sum(n * n for n in counts.values() if n > cap) * cap**2 <= sum(
                n**4 for n in counts.values()
            )


def check_gram(primes, classes, offsets):
    # The character calculation with one real quadratic character per prime.
    for h in (2, 3, 5):
        left = 0
        right = 0
        for p in primes:

            def char(k):
                r = pow(k % p, (p - 1) // 2, p)
                return -1 if r == p - 1 else r

            for y in classes[p]:
                for v in primes:
                    if y not in classes[v]:
                        continue
                    sums = Counter()
                    for k in offsets[y, v]:
                        sums[k % h] += char(k)
                    left += sum(s * s for s in sums.values())
        for y in set().union(*classes.values()):
            active = [p for p in primes if y in classes[p]]
            for v in active:
                for k in offsets[y, v]:
                    for ell in offsets[y, v]:
                        if (k - ell) % h:
                            continue
                        for p in active:
                            t = pow((k * ell) % p, (p - 1) // 2, p)
                            right += -1 if t == p - 1 else t
        assert left == right and left > 0


def check_exponents():
    p0 = F("2.1577")
    for r in (F("1"), F("1.003")):
        b, a, u, w = p0, p0, F(".2113"), F("3.68460")
        beta = w - a
        c = b + r - 1
        mu = 2 + r - b
        for gamma in (F(0), F(".02")):
            e = F(".0002")
            t0 = u + b + c + a + 2 * mu - 2 * e + 2 * gamma - 1 - r
            assert t0 == 2 + u + a + 2 * r - 2 * e + 2 * gamma
            base = 2 * (2 + u + a + 2 * r - 2 * e) - u - 2 * c - (b + r) / 2
            assert 2 * t0 - u - 2 * c - (b + r) / 2 == base + 4 * gamma
            raw = beta + 4 - b - 4 * mu
            assert raw == w - a - 4 - 4 * r + 3 * b


def main():
    rng = Random(375)
    primes = (31, 37, 41, 43, 47, 53, 59, 61)
    width = 900
    for sample in range(3):
        classes = {p: set(range(rng.randrange(p), width + 1, p)) for p in primes}
        tests, counts, offsets, duplicate = records_for(primes, classes)
        check_weight(tests, counts, width, primes)
        check_gram(primes, classes, offsets)
        print(
            sample,
            "tests",
            sum(tests.values()),
            "eligible",
            sum(counts.values()),
            "reused edges",
            duplicate,
            "max n",
            max(counts.values()),
        )
    check_exponents()
    print("All finite path, Gram, weight and exponent checks passed.")


if __name__ == "__main__":
    main()
