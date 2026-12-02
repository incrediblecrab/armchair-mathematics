```python
from collections import defaultdict
from functools import cache
from math import comb, factorial, prod
import sympy as sp

@cache
def stirling(n, k):
    if k < 0 or k > n:
        return 0
    if n == 0:
        return int(k == 0)
    return k * stirling(n - 1, k) + stirling(n - 1, k - 1)

@cache
def partitions(u, v, h, k):
    # Exactly k of h distinguished objects survive as singleton blocks.
    return comb(h, k) * sum(
        (-1)**j * comb(h-k, j) * stirling(u-k-j, v-k-j)
        for j in range(h-k+1)
    )

@cache
def above(b, h, z, v, g):
    # b nonzero blocks, h unmarked coordinate singletons, z = zero block exists.
    counts = defaultdict(int)
    for i in range(h+1):
        for j in range(b-h+1):
            u = b-i-j
            if u < v or (not z and (i, j) == (1, 0)):
                continue
            weight = comb(h, i) * comb(b-h, j) * g**(u-v)
            for k in range(min(v, h-i)+1):
                n = partitions(u, v, h-i, k)
                if n:
                    counts[k, bool(z or i+j)] += weight*n
    return tuple((k, zz, n) for (k, zz), n in counts.items())

def sample(r, g):
    full = (1 << (r-1)) - 1

    @cache
    def flags(b, h, z, mask):
        if not mask:
            return 1
        bit = mask & -mask
        v = r - bit.bit_length()
        return sum(n * flags(v, k, zz, mask ^ bit)
                   for k, zz, n in above(b, h, z, v, g))

    @cache
    def direct(b, h, z, x):
        # Z(y)_AB = y^rankdiff for comparable A,B. From Definitions 2.4,
        # 2.8 and 3.1: (x Z(-x) - Z(-1)) H* = (x-1) Z(-x).
        ans = (-x)**b
        for v in range(b):
            d = b-v
            a, rem = divmod(x*(-x)**d - (-1)**d, x-1)
            assert rem == 0
            ans -= a * sum(n*direct(v, k, zz, x)
                           for k, zz, n in above(b, h, z, v, g))
        return ans

    result = []
    for s in range(r+1):
        beta = [flags(r, r-s, False, m) for m in range(full+1)]
        assert beta[1] == s + g*comb(r, 2)
        for i in range(r-1):
            bit = 1 << i
            for m in range(full+1):
                if m & bit:
                    beta[m] -= beta[m ^ bit]
        assert min(beta) >= 0
        G = [0]*4
        for S in range(1 << (r-2)):
            if not (S & (S << 1)):
                G[S.bit_count()] += beta[full ^ S]
        assert G[0] == prod(1+j*g for j in range(r-1))*((r-1)*(g-1)+s)
        for x in range(2, r+2):
            assert direct(r, r-s, False, x) == sum(
                c*x**i * (1+x)**(r-1-2*i) for i, c in enumerate(G)
            )
        result.append(G)
    return result

q = sp.symbols("q")  # q = g-2
Q = sp.Poly(q, q, domain=sp.ZZ)

def interpolate(values):
    P, basis = 0*Q, Q**0
    for i in range(len(values)):
        a, rem = divmod(values[0], factorial(i))
        assert rem == 0
        P += a*basis
        basis *= Q-i
        values = [b-a for a, b in zip(values, values[1:])]
    return P

def disc(c):
    d, b, a, l = c  # l*t^3 + a*t^2 + b*t + d
    return a**2*b**2 - 4*l*b**3 - 4*a**3*d - 27*l**2*d**2 + 18*l*a*b*d

def isolators(P):
    return [] if P.degree() <= 0 else P.intervals(inf=0, eps=sp.Rational(1, 32))

bad = []
for r in (7, 8):
    # Total phase exponent = r minus the total number of blocks sent to
    # zero along the flag completed by the top; hence degree <= r-1.
    samples = [sample(r, g) for g in range(2, r+3)]
    polys = []
    for s in range(r+1):
        c = [interpolate([row[s][i] for row in samples[:r]]) for i in range(4)]
        assert [p.eval(r) for p in c] == samples[r][s]
        polys.append(c)

    affine = all(polys[s][i] == polys[0][i] + s*(polys[1][i]-polys[0][i])
                 for s in range(r+1) for i in range(4))
    print("rank", r, "all four coefficients affine in s:", affine)
    for s in ([0, 1] if affine else range(r+1)):
        print("s =", s, "G coefficients [t^0,...,t^3], each in ascending powers of q:",
              [p.all_coeffs()[::-1] for p in polys[s]])

    for s, c in enumerate(polys):
        D, L = disc(c), c[3]
        assert not L.is_zero
        rd, rl = isolators(D), isolators(L)
        # Test integer roots and at least one integer in every sign cell
        # on [0,infinity) containing integers, including the unbounded cell.
        points = {0}
        for (lo, hi), mult in rd + rl:
            points.update(range(max(0, int(sp.floor(lo))-1), int(sp.ceiling(hi))+2))
        for n in sorted(points):
            d, b, a, l = (p.eval(n) for p in c)
            if (l and D.eval(n) < 0) or (not l and a and b*b-4*a*d < 0):
                bad.append((r, s, n+2, (d,b,a,l), D.eval(n) if l else b*b-4*a*d))
        print("s =", s, "deg(D), min coeff(D(q)), D(0), nonnegative root isolators of D and L:",
              D.degree(), min(D.all_coeffs()), D.eval(0), rd, rl)
    print("example (r,s,g), G ascending:", (r, r//2, 2), samples[0][r//2],
          flush=True)

print("Certified counterexample parameters, cubics and discriminants:", bad)
```
