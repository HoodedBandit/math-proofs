"""Rational comparisons for the adjacent character moment and diameter 3.68812.

Run directly or add --show to print every exact multiplier.
Only the affine basis and exact certificate validator are imported.
"""

from fractions import Fraction as R
from several_pairs_check import delta, lam, alpha, z, q, e, x, t, M, nu, one, prove

W = R("3.68812")
B = 4 - W / 2
K = 3 * W / 2 - 5
U = 5 * W / 2 - 9
E = 4 - W
Ystar = 2 * B + U
Dstar = R(13, 6) + W / 12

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


Y = 2 * a + u
T0 = u + a + 4 * one + 2 * z - 2 * e
G = 2 * T0 - u - 2 * c - (b + r) / 2
LO = R(".22")
HI = R(".43")
S = R("2.8095")
mass = b + Q
Delta = 2 * b - c - 2 * one
theta = R(1, 2)


def facts(lo, hi):
    low = (
        Dstar * one
        - R(12, 5) * e
        - (U * one - u)
        + R(26, 21) * delta
        + R(4, 3) * lam
        + R(4, 7) * alpha
        + R(16, 21) * z
    )
    F = 4 * one - w + alpha + 2 * z - v + e + tau
    xamp = Ystar * x + lo * (lam - 2 * z) - 3 * hi * delta / 2
    xcoeff = xamp - q * hi
    gap = F - K * x + lo * (K * one - k)
    f = dict(
        low=M - low, tau=tau, tau1=v - tau, unf=2 * a + 8 * t - 16 * F + 8 * K * x - M
    )
    for j, ell in [(1, 0), (1, 4), (4, 0), (4, 4), (5, 0), (5, 3)]:
        f[f"M{j}{ell}"] = 2 * a + 2 * j * t - xcoeff - 4 * ell * gap - M
    return f, xamp


def start():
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
    assert W < R(26, 7) and 2 * U < R(".8") and E - U > 0
    assert 2 * (E - U) > K - R(".52")
    assert 2 * B / 8 > K > R(".52")
    assert (2 * B + R(".15") - 6 * K) / 4 > R(".317")
    assert E + R(".15") > R(".317") and 2 * B / 10 > R(".317")
    assert 3 * R(".095") > R(".055") + R(".22") and 2 * R(".095") < R(".194")
    assert Y == Ystar * one + lam - 2 * z - 3 * delta / 2
    assert u == U * one - 5 * delta / 2 - lam - 2 * alpha - 2 * z
    print("Diameter exponent", W, "lengths and preliminary comparisons checked.")
    f, _ = facts(R(0), R(1))
    prove("tau < .52 x", tau - R(".52") * x, f, "tau1 low unf")
    prove("tau < .317 x", tau - R(".317") * x, f, "low M14 M44")
    prove("v > .15", R(".15") * one - v, f, "tau low M40 M44", "lambda x t M")
    prove("x > .22", LO * one - x, f, "low M53 M50")
    prove("x < .43", x - HI * one, f, "low M10 M14 M53", "lambda x t M")
    f, _ = facts(LO, HI)
    prove("g < .055", g - R(".055") * one, f, "low M10 M53 M50", "lambda x t M")
    prove("u-z > .194", z - u + R(".194") * one, f, "low M10 M53 M50", "lambda x t M")
    prove("2e+z < u", 2 * e + z - u, f, "low M10 M53 M50", "e x t M")
    prove("restoring paths", Q + c - a - R(".44") * one, f, "M10 M53 M50")
    prove("point diagonal", u + M + one + 2 * r - T0, f, "M10 M53 M50")
    prove("equal prime and character", b + r + Q + 2 * beta - u - G, f, "M10 M53 M50")
    prove("equal prime only", b + r + 2 * Q + beta + 3 * a / 8 - G, f, "M10 M53 M50")


def moment():
    L = R(".255")
    assert U < L < E and 2 * (K + 1) - L < S
    assert 2 * beta == 2 * (K + 1) * one - 3 * delta - 2 * lam - 2 * alpha
    f, xamp = facts(LO, HI)
    # The three possible maxima in adjacent-short (1), including zero.
    for name, loss in (
        ("0", 0 * one),
        ("P", (2 * a - 9 * u - mass + Delta) / 36),
        ("L", (18 * L * one - 10 * u - mass + Delta) / 36),
    ):
        base = beta + 2 * mass - (1 - theta) * Delta - G + loss
        triv = base + theta * (nu - u)
        short = base + theta * (2 * a - nu - mass)
        long = base + theta * (S * one - u - mass)

        def gain(j):
            return LO * (Y / 2 - nu) - j * (q + tau)

        def amp(j):
            return base + theta * (
                2 * a - xamp + (2 * HI - 1) * nu + j * (q + 2 * t) - mass
            )

        f.update(triv=triv, short=short, amp1=amp(1))
        prove(name + " mixed diagonal", base, f, "M10 M53 M50")
        prove(name + " Young long term", long, f, "M10 M53 M50")
        prove(
            name + " conditional gain(1)", -gain(1), f, "M10 M40 M44 short", "nu x t M"
        )
        prove(
            name + " conditional gain(3)", -gain(3), f, "M53 M50 short amp1", "nu x t M"
        )
        prove(name + " three amplifiers", amp(3), f, "M14 M53 M50 triv", "nu x t M")


if __name__ == "__main__":
    start()
    moment()
    print("All certificate weights and linear comparisons checked over the rationals.")
