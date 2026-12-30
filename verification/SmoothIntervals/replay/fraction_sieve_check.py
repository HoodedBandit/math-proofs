"""Rational enclosures for fraction-sieve.md. No floating-point tests."""
from fractions import Fraction as Q

# Each grid tick has width 10^-5 in the exponents.
R = 100000
S = 10**15
N = 12
TH, B, W = 40180, 40179, 4230
D, D0, A = 15400, 13900, 1200
V = R - 2*B
LOW = V - D - W
BANDS = ((0, 2400, 2), (2400, 3300, 3), (3300, 3700, 4),
         (3700, 3900, 5), (3900, 4050, 6), (4050, 4160, 8), (4160, W, 14))


def up(a, b):
    return (a + b - 1) // b


def series(p, q):
    # Lower and upper bounds scaled by S for log(p/q), 1 <= p/q <= 2.
    assert q <= p <= 2*q
    a, b = p - q, p + q
    t = sum((2*S*a**j) // (j*b**j) for j in range(1, 2*N, 2))
    # Each flooring costs <1. Tail <= 2*(1/3)^(2N+1)/(1-1/9).
    return t, t + N + up(9*S, 4*3**(2*N+1))


TWO = series(2, 1)


def ln(p, q):
    assert 0 < q <= p
    k = 0
    while p > 2*q:
        q *= 2
        k += 1
    a, b = series(p, q)
    return a + k*TWO[0], b + k*TWO[1]


def bounds():
    mu = total = 0
    for t in range(D0, D):
        u0, u1 = max(A, t-D0), max(A, t+1-D0)
        low = S + ln(t-u1, u1)[0]
        high = S + ln(t+1-u0, u0)[1]
        mu += up(high, t)
        total += low * (2*W - V + t) // ((t+1)*R)
    common = 0
    for u in range(A, D0):
        p, q = min(D0, D-u), max(A, D0-u-1)
        lg = ln(p, q)[1]
        common += up(lg*lg, u*S)
    pair = up(mu*mu, S) + common
    first = second = 0
    for x, y, k in BANDS:
        # Integrate the polynomial majorant exactly on each band.
        c = Q(13*W-B,3)+60
        e = Q(23*W-2*B,6)+45
        def primitive(v):
            t = Q(W-v,B)
            return (B*(t**2/2-t**3/6+t**4/12)
                    + Q(51,260*B*R)*max(0,c-v)**3 + Q(18,23*B*R)*max(0,e-v)**3)
        t = (k+1)*(primitive(x)-primitive(y))*S/R
        first += up(t.numerator,t.denominator)
        second += up((y-x)*pair, R*k)
    return total, mu, common, pair, first, second


def analytic():
    assert 0 < LOW < W and V-D > W and V-D0 < 2*W
    assert D0 > 2*A and D < 2*D0 and TH*3 > R and 11*TH < 5*R
    assert D+Q(1,10) < Q(9*TH-3*R,4) and D+60000 < R
    assert W+2*D+Q(1,10) < TH
    assert all(a[1] == b[0] for a,b in zip(BANDS,BANDS[1:]))
    assert BANDS[0][0] == 0 and BANDS[-1][1] == W
    excess = []
    for s in (0,3000,W):
        r = max(3000,s)
        alpha = 3*r+30
        beta = Q(2*B-5*r,3)-30
        assert beta > 19700 and alpha <= 12720
        assert alpha+s < beta and 3*alpha < 2*beta
        assert 5*beta/2 > B+W and 3*alpha < B
        assert alpha+1 < D and alpha-s > 5900
        assert alpha-beta/2 < 2900
        for tau in (B+s-Q(1,2),B+s+Q(1,2)):
            for n in (alpha-Q(1,2),beta+Q(1,2)):
                rho = s+2
                assert 3*rho < n
                powers = (R-3*tau+7*rho, 3*n-2*tau+7*rho,
                          -2*n+6*rho, n+tau+6*rho-R)
                excess.extend(-t for t in powers)
    assert min(excess) >= 40
    print("minimum margin in the eighth powers:", min(excess)/R)
    k = Q(B+W,R)
    y = Q(985,10000)
    lam = Q(1272,10000)
    c = Q(29,1000)
    assert 1/(2*y) < Q(51,10)
    assert 1/y+1/(Q(B,R)-lam)+k*c/(4*y**3)+k*c**2/(24*y**4) < 18
    assert Q(13*3000-B,3)+60 < 0 and Q(23*3000-2*B,6)+45 < 0
    for _,_,j in BANDS:
        for r in range(51):
            assert (j+1)*j+r*(r-1)-2*j*r == (r-j)*(r-j-1) >= 0


def fractions():
    from collections import Counter
    from itertools import product
    from math import gcd, lcm
    tested = 0
    # Directly test the lcm restrictions on exact equalities.
    for j0,n0 in ((1,3),(2,9),(2,15),(3,28)):
        assert j0**3 <= n0
        data = [Q(j,n) for j in range(j0,2*j0)
                for n in range(n0,2*n0)]
        pairs = Counter(a-b for a,b in product(data,repeat=2))
        energy = sum(v*v for v in pairs.values())
        # Every distinct pair difference is separated by (2N)^-4.
        vals = sorted(pairs)
        assert all(y-x >= Q(1,(2*n0)**4) for x,y in zip(vals,vals[1:]))
        nodes = {}
        for a,b in product(data,repeat=2):
            nodes.setdefault(a-b, []).append((a.denominator,b.denominator))
        for group in nodes.values():
            for left,right in product(group,repeat=2):
                ds = left+right
                assert lcm(*ds)**2 <= ds[0]*ds[1]*ds[2]*ds[3]
                g = min(gcd(ds[i],ds[j]) for i in range(4) for j in range(i))
                assert lcm(*ds)*g**3 <= ds[0]*ds[1]*ds[2]*ds[3]
                tested += 1
        assert energy == sum(len(g)**2 for g in nodes.values())
    print("exact rational quadruples checked with multiplicity:", tested)


def crossing():
    """Expand the stopped sieve on model prime weights including repeated factors."""
    from itertools import combinations_with_replacement as choose
    model = [45, 760, 2100, 3400, 4520, 5390, 6330, 7830, 8870, 9420,
             9950, 10480, 12040, 12760, 15450, 19400, 19900, 25000]
    # Sorted increasing integer weights in units of 10^-5.
    tests = crossings = 0
    for s,g in [(3000,2600),(4230,0),(4100,1500),(3650,3600)]:
        alpha,beta = 3*s+30,Q(2*B-5*s,3)-30
        lam = alpha-g
        y = min(lam,beta/2)
        for factors in choose(model,5):
            small = sorted(set(t for t in factors if t < y),reverse=True)
            result = 0
            # Each subset here corresponds to a squarefree divisor.
            for mask in range(1<<len(small)):
                chosen = [t for i,t in enumerate(small) if mask>>i & 1]
                weight = sum(chosen)
                sign = (-1)**len(chosen)
                if weight < lam:
                    result += sign
                elif weight-chosen[-1] < lam:
                    assert weight <= beta
                    assert alpha <= weight <= beta or alpha <= weight+g <= beta
                    rem = list(factors)
                    for t in chosen:
                        rem.remove(t)
                    if not rem or min(rem) >= chosen[-1]:
                        result += sign
                    crossings += 1
            assert result == int(not small)
            # Count the subtracted term by its least forbidden factor.
            for p in set(factors):
                if not lam <= p <= beta:
                    continue
                assert alpha <= p <= beta or alpha <= p+g <= beta
                rem = list(factors)
                rem.remove(p)
                if all(q >= y and not lam <= q < p for q in rem):
                    result -= 1
            assert result == int(all(t >= y and not lam <= t <= beta for t in factors))
            tests += 1
    print("stopped sieve examples and crossing terms:",tests,crossings)


def show(x):
    return f"{x//S}.{x%S:015d}"


def main():
    analytic()
    fractions()
    crossing()
    total, mu, common, pair, first, second = bounds()
    for label, x in (("all lower", total), ("mu upper", mu),
                     ("shared upper", common), ("pair upper", pair),
                     ("first upper", first), ("extra upper", second),
                     ("net lower", total-first-second)):
        print(label, show(x))
    assert total*10**6 > 12002*S and pair*10**6 < 266142*S
    assert first*10**6 < 7368*S and second*10**6 < 4482*S
    assert total-first-second > S*15//100000


if __name__ == "__main__":
    main()
