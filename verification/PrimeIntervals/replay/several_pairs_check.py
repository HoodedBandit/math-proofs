"""Rational certificates for the several-pairs diameter bound.

Uses no optimizer. For each claim the named rows give a nonnegative
combination. Solve for their multipliers by coefficient cancellation.
Check the resulting constant and *all* remaining coefficients exactly.
Pass --show for the multipliers and the exact upper bounds.
"""

import sys
from fractions import Fraction as R

W = R("3.686348")
B = 4 - W / 2
K = 3 * W / 2 - 5
U = 5 * W / 2 - 9
E = 4 - W
Ystar = 2 * B + U
Dstar = R(13, 6) + W / 12
VARS = "delta lambda alpha z q e x t M nu one".split()
SHOW = "--show" in sys.argv


class Form(tuple):
    """Coefficients of an affine expression, constant last."""

    def __add__(self, other):
        return Form(i + j for i, j in zip(self, other, strict=True))

    def __neg__(self):
        return Form(-i for i in self)

    def __sub__(self, other):
        return self + (-other)

    def __mul__(self, k):
        return Form(i * R(k) for i in self)

    __rmul__ = __mul__

    def __truediv__(self, k):
        return self * (R(1) / k)


delta, lam, alpha, z, q, e, x, t, M, nu, one = (
    Form(R(i == j) for j in range(len(VARS))) for i in range(len(VARS))
)
w = W * one - delta
b = B * one + delta / 2 + lam
a = b + alpha
c = b + z
r = one + z
k = w - a - r
beta = w - a
u = 2 * k + b - 3 * one
v = u - q
g = 2 * lam - alpha - 4 * z
tau = t + v / 2
Q = M - b + 2 * e


def eliminate(objective, rows, variables):
    """Solve [row coefficients] [multipliers] = -[objective coefficients]."""
    n = len(rows)
    assert len(variables) == n
    mat = [
        [row[i] for row in rows] + [-objective[i]] for i in map(VARS.index, variables)
    ]
    for j in range(n):
        h = next(i for i in range(j, n) if mat[i][j])
        mat[j], mat[h] = mat[h], mat[j]
        pivot = mat[j][j]
        mat[j] = [val / pivot for val in mat[j]]
        for i in range(n):
            if i != j:
                coeff = mat[i][j]
                mat[i] = [
                    val - coeff * entry
                    for val, entry in zip(mat[i], mat[j], strict=True)
                ]
    return [row[-1] for row in mat]


def prove(target, objective, facts, labels, pivots="x t M"):
    """Prove objective < 0 under the selected nonnegative facts."""
    labels = labels.split()
    rows = [facts[key] for key in labels]
    weights = eliminate(objective, rows, pivots.split())
    residual = objective
    for row, weight in zip(rows, weights, strict=True):
        assert weight >= 0, (target, weight)
        residual = residual + row * weight
    # delta, lambda, alpha, z, q, e are nonnegative.
    assert max(residual[:6]) <= 0, (target, residual)
    assert not any(residual[6:-1]), (target, residual)
    upper = residual[-1]
    assert isinstance(upper, R) and -1 < upper < 0, (target, upper)
    # Round only the printed upper estimate, always toward positive infinity.
    print(f"Gap for {target:<30} >= 0.{(-upper * 10**8) // 1:08d}")
    if SHOW:
        print("  upper", upper)
        print("  add", dict(zip(labels, map(str, weights), strict=True)))
        print("  residual", dict(zip(VARS[:6], map(str, residual[:6]), strict=True)))


def forms(weighted, lo, hi):
    lo, hi = R(lo), R(hi)
    assert 0 <= lo <= hi <= 1
    xi = g / 6 if weighted else 0 * one
    factor = R(12, 5) if weighted else R(6, 5)
    low = (
        Dstar * one
        - factor * e
        - (U * one - u)
        + R(26, 21) * delta
        + R(4, 3) * lam
        + R(4, 7) * alpha
        + R(16, 21) * z
    )
    F = 4 * one - w + alpha + 2 * z - v + e - xi + tau
    xamp = Ystar * x + (lam - 2 * z) * lo - R(3, 2) * delta * hi
    xcoeff = xamp - q * hi
    gap = F - K * x + lo * (K * one - k)
    facts = dict(
        low=M - low,
        tau=tau,
        tau1=v - tau,
        g=g,
        xlo=x - lo * one,
        nuy=beta - nu,
        nul=nu - u,
        unf=2 * a + 8 * t - 16 * F + 8 * K * x - M,
    )
    if weighted:
        facts["cap"] = R(".04") * one - g
    for j, ell in [(1, 0), (1, 4), (4, 0), (4, 4), (5, 0), (5, 3)]:
        facts[f"M{j}{ell}"] = 2 * a + 2 * j * t - xcoeff - 4 * ell * gap - M
    return facts, xi, xamp


def stages(weighted):
    print("Weighted" if weighted else "Original")
    f, _, _ = forms(weighted, 0, 1)
    prove("tau < .52 x", tau - R(".52") * x, f, "tau1 low unf")
    prove("tau < .30 x", tau - R(".30") * x, f, "low M14 M44")
    if weighted:
        prove("v > .15", R(".15") * one - v, f, "tau low M40 M44 cap", "lambda q x t M")
    else:
        prove("v > .15", R(".15") * one - v, f, "tau low M40 M44", "lambda x t M")
    prove("x > .28", R(".28") * one - x, f, "low M53 M50")
    if weighted:
        prove("x < .43", x - R(".43") * one, f, "low M10 M14 M53 cap", "lambda e x t M")
    else:
        prove("x < .43", x - R(".43") * one, f, "low M10 M14 M53", "lambda x t M")

    f, xi, _ = forms(weighted, ".28", ".43")
    if not weighted:
        prove("g < .04", g - R(".04") * one, f, "low M10 M53 M50", "lambda x t M")
        prove("u-z > .19", z - u + R(".19") * one, f, "low M10 M53 M50", "lambda x t M")
        return
    prove("restoring paths", Q + c - a - R(".44") * one - 2 * xi, f, "M10 M53 M50")
    prove("2e+z < u", 2 * e + z - u, f, "low M10 M40 M53 cap", "lambda e x t M")
    T0 = u + a + 4 * one + 2 * z - 2 * e + 2 * xi
    G = 2 * T0 - u - 2 * c - (b + r) / 2
    prove("point diagonal", u + M + one + 2 * r - T0, f, "M10 M53 M50")
    prove("equal prime and character", b + r + Q + 2 * beta - u - G, f, "M10 M53 M50")
    prove("equal prime only", b + r + 2 * Q + beta + 3 * a / 8 - G, f, "M10 M44 M50")
    prove("full list diagonal", beta + 2 * (b + Q) - G, f, "M10 M53 M50")

    for lo, hi in [(".28", ".36"), (".36", ".43")]:
        print(f"{lo} <= x <= {hi}")
        f, _, xamp = forms(weighted, lo, hi)

        def cost(j):
            return (
                beta + b + Q + 2 * a - xamp + (2 * R(hi) - 1) * nu + j * (q + 2 * t) - G
            )

        def gain(j):
            return xamp / 2 - R(hi) * nu - j * (q + tau)

        # The weaker upper cost for one amplifier must be nonnegative
        # if it is to leave a possible contribution of size d^G.
        f["possible"] = cost(1)
        if lo == ".28":
            prove("gain(1) > 0", -gain(1), f, "g low nuy M53 M50", "lambda nu x t M")
            prove(
                "conditional gain(4) > 0",
                -gain(4),
                f,
                "low M53 M50 possible",
                "nu x t M",
            )
            prove("cost(4) < G", cost(4), f, "low M44 M53 nul", "nu x t M")
        else:
            prove("gain(1) > 0", -gain(1), f, "g xlo low nuy M44", "lambda nu x t M")
            prove(
                "conditional gain(4) > 0",
                -gain(4),
                f,
                "xlo M44 M53 possible",
                "nu x t M",
            )
            prove("cost(4) < G", cost(4), f, "xlo M44 nul", "nu x M")


def main():
    # Section 29 of the incidence proof. The additive coefficients
    # in the last four columns attain their minima in the sixth row.
    col = [
        R(7, 2) - W / 4,
        Dstar,
        R(7, 5) + 3 * W / 10,
        1 + 25 * W / 62,
        R(1, 13) + 17 * W / 26,
        53 * W / 42 - R(15, 7),
        73 * W / 82 - R(33, 41),
    ]
    assert min(col) == Dstar
    assert W < R(26, 7)
    assert 2 * U < R(".8")
    assert E - U > 0 and W - B < B and W - B > U
    assert 2 * B / 8 > K > R(".52")
    assert (2 * B + R(".15") - 6 * K) / 4 > R(".30")
    assert 2 * B / 10 > R(".30")
    assert E + R(".15") > R(".30")
    assert 3 * R(".09") - R(".04") > R(".22")
    assert 2 * R(".09") < R(".19")
    assert 2 * a + u == Ystar * one + lam - 2 * z - 3 * delta / 2
    assert u == U * one - 5 * delta / 2 - lam - 2 * alpha - 2 * z
    print("Diameter exponent", W, "base parameters and lengths checked")
    stages(False)
    stages(True)
    print("All linear comparisons are strict by exact rational arithmetic.")


if __name__ == "__main__":
    main()
