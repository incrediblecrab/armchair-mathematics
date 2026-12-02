```python
from functools import cache
from fractions import Fraction
from math import comb, factorial, prod
import sympy as S

x, z, u = S.symbols("x z u")
P = S.Poly
one = P(1, z)
zero = P(0, z)
Z = P(z, z)

# Length-l permutations, indexed by first entry minus one:
# a forbids the first descent; b permits it. Both forbid consecutive descents.
a = b = [one]
refined = {1: b}
for l in range(2, 20):
    aa = [sum(b[k:], zero) for k in range(l)]
    bb = [aa[k] + Z * sum(a[:k], zero) for k in range(l)]
    a, b = aa, bb
    refined[l] = b

@cache
def Q(j):
    return P.from_list([(-1)**j] * (j + 1), x)

@cache
def H(r, t):
    if t == r - 1:
        return P(0, x)  # polynomial extension used only for G_r(r-1)
    h = P((-x)**r, x) - Q(r)
    for j in range(1, r):
        h -= comb(t, j) * Q(j) * H(r-j, t-j)
    return h

def rational_inside(lo, hi):
    lo = Fraction(lo)
    if hi == S.oo:
        return Fraction(lo.numerator // lo.denominator + 1)
    hi = Fraction(hi)
    mid = (lo + hi) / 2
    bound = 1
    while True:
        v = mid.limit_denominator(bound)
        if lo < v < hi:
            return v
        bound *= 2

for r in range(6, 21):
    m, d = r-1, (r-1)//2
    # L=(t+1)t...(t-m+1), u=t-m. The proposed numerator is
    # sum_i i (m falling i) ((u+1) rising (m-i)) b[m,i-1].
    B = [zero for _ in range(m)]
    rising = P(1, u)
    for i in range(m, 0, -1):
        v = (i * factorial(m) // factorial(m-i)) * refined[m][i-1]
        for (j,), c in rising.terms():
            B[j] += c*v
        rising *= P(u + m-i+1, u)

    # Independently check the cleared numerator against Q H*=C.
    # Prop. 6.9 bounds its degree in u by m-1: the normalized coefficients
    # are multiples of (t-m)/(t-j), 0<=j<m, before taking the difference.
    basis = [P(x**k*(1+x)**(m-2*k), x) for k in range(d+1)]
    for v in range(m+1):
        t = m+v
        exact = factorial(m)*((t+1-m)*H(r,t+1) - (t+1)*H(r,t))
        coeff = sum((f*v**j for j, f in enumerate(B)), zero)
        rebuilt = sum((coeff.nth(k)*basis[k] for k in range(d+1)), P(0,x))
        assert rebuilt == exact, (r, t)

    assert all(f.nth(0) > 0 and f.nth(d) >= 0 for f in B)
    assert B[0].nth(d) > 0
    if r == 6:
        print("r=6, ascending u-coefficients, L=(u+1)...(u+6)")
        print("  [z^0] LD:", [int(f.nth(0)) for f in B])
        print("  -36 LD(-1/6):", [int(-36*f.eval(-S.Rational(1,6))) for f in B])
        print("  [z^2] LD:", [int(f.nth(2)) for f in B])
        cuts = [Fraction(1,6)]
    else:
        roots = []
        for f in B:
            iv = f.intervals(eps=S.Rational(1,10**16))
            assert sum(mult for _, mult in iv) == f.degree(), (r, f)
            row = []
            for (lo, hi), mult in reversed(iv):
                assert hi < 0
                row.extend([(-hi, -lo)]*mult)
            row += [(S.oo,S.oo)]*(d-len(row))
            roots.append(row)
        cuts = []
        for j in range(d-1):
            lo = max(row[j][1] for row in roots)
            hi = min(row[j+1][0] for row in roots)
            if lo >= hi:
                print("NO STRICT POWER-BASIS GAP", r, j+1, lo, hi)
                break
            cuts.append(rational_inside(lo,hi))

    for j, c in enumerate(cuts, 1):
        assert all((-1)**j*f.eval(-S.Rational(c.numerator,c.denominator)) > 0
                   for f in B), (r, c)
    print("rank", r, "degree", d, "cuts from 0 toward -infinity:",
          ", ".join(str(-c) for c in cuts),
          "FULL" if len(cuts)==d-1 else "PARTIAL", flush=True)
```
