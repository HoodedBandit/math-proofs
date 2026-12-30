"""Arithmetic, incidences and signed paths used in offset-planes.md."""

from collections import Counter, defaultdict
from fractions import Fraction as Q
from itertools import product


def margins():
    mu0 = (Q("3.558") - 2) / 2
    assert mu0 == Q(".779")
    box = product(
        [mu0, Q("1.0001")], [Q("2.1577"), Q("2.1581")], [Q("2.1577"), Q("2.1582")]
    )
    for mu, a, c in box:
        energy = Q("3.558") + mu - Q("1.5269")
        zlo = c + Q("3.558") - 2 * mu - a
        zhi = 3 * c - Q("3.558") - mu
        bmin = Q("3.558") - mu - c
        nmin = Q("3.558") + mu - c
        assert zlo > Q("1.5573") and zhi < Q("2.1377")
        assert nmin > Q("2.1787") and nmin - c >= Q(".0206")
        assert energy >= Q("2.8101")
        assert energy + Q("3.6846") - 3 * c >= Q(".0201")
        assert bmin > 0 and Q("1.5579") - mu > Q(".54")
    print("eight exponent corners pass, gains at least .0206 and .0201 before losses")


def planes(W, classes, P):
    D = max(W) - min(W)
    Y = D // P
    assert all(P <= v < 2 * P and v * v > D for v in classes)
    V = {x: {v for v, r in classes.items() if (x - r) % v == 0} for x in W}
    offsets = {
        (x, v): {(z - x) // v for z in W if z != x and v in V[z]}
        for x in W
        for v in V[x]
    }
    r = Counter(x - z for x in W for z in W)
    energy = sum(t * t for t in r.values())
    proj = Counter()
    cnt_pairs = Counter()
    hits = overlap2 = paths = 0
    assert sum(map(len, offsets.values())) == sum(
        sum(v in V[x] for x in W) * (sum(v in V[x] for x in W) - 1) for v in classes
    )
    for h in range(1, P):
        nodes = {(k, x) for x in W for k in range(-Y, Y + 1) if k and x - h * k in W}
        assert len(nodes) == sum(r[h * k] for k in range(-Y, Y + 1) if k)
        for k, x in nodes:
            cnt_pairs[x, x - h * k] += 1
        lines = {(v, y) for y in W for v in V[y] if v - h in V[y]}
        assert len(lines) == len({v for v, _ in lines})
        on_point = defaultdict(set)
        on_line = {}
        for v, y in lines:
            ks = offsets[y, v] & offsets[y, v - h]
            on_line[v, y] = {(k, x) for k, x in nodes if x == y + v * k}
            assert on_line[v, y] == {(k, y + v * k) for k in ks}
            overlap2 += len(ks) ** 2
            for node in on_line[v, y]:
                on_point[node].add((v, y))
        seen = set()
        for point, incident in on_point.items():
            k, x = point
            assert len(incident) <= sum(-k in offsets[x, v] for v in V[x])
            assert len(incident) <= sum(
                -k in offsets[x - h * k, v] for v in V[x - h * k]
            )
            hits += len(incident)
            proj[point] += 1
            for v, y in incident:
                for k0, x0 in on_line[v, y] - {point}:
                    for v0, y0 in incident - {(v, y)}:
                        gap = y0 + v0 * k0 - x0
                        assert (v - v0) * (k - k0) == gap and 0 < abs(gap) <= 3 * D
                        key = (k0, x0, v0, y0, k - k0)
                        assert key not in seen
                        seen.add(key)
                        paths += 1
    assert overlap2 * 2 == sum(
        len(offsets[y, v] & offsets[y, w]) ** 2
        for y in W
        for v in V[y]
        for w in V[y]
        if v != w
    )
    tau = Counter(j for d in range(1, D + 1) for j in range(d, D + 1, d))
    assert all(j <= tau[abs(x - y)] for (x, y), j in cnt_pairs.items())
    print(
        "members, energy, hits, overlap squares, paths, max projection",
        len(W),
        energy,
        hits,
        overlap2,
        paths,
        max(proj.values(), default=0),
    )
    return paths


if __name__ == "__main__":
    margins()
    residues = {23: -87, 29: 0, 31: -111, 37: 0, 41: 11, 43: -148}
    assert planes(set(range(-205, 206)), residues, 23) > 0
    assert planes({x for x in range(-205, 206) if x % 7 != 2}, residues, 23) > 0
    assert planes(set(range(-205, 206)), dict.fromkeys(residues, 0), 23) == 0
    planes(set(range(103, 182)), {11: 0, 13: 0, 17: 0, 19: 0}, 11)
