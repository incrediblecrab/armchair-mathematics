```python
from functools import cache
from math import comb, factorial, prod
from fractions import Fraction
from collections import Counter
import sympy as sp

# Test whether the observed separators certify the whole integer tail m >= 2.
seps = {
    9:  ["-7", "-1/2", "-1/8"],
    10: ["-2", "-1/4", "-1/16"],
    11: ["-10", "-1/2", "-1/8", "-1/32"],
    12: ["-2", "-1/2", "-1/8", "-1/32"],
    13: ["-13", "-1", "-1/4", "-1/16", "-1/64"],
    14: ["-3", "-1/2", "-1/4", "-1/16", "-1/64"],
    15: ["-17", "-1", "-1/2", "-1/8", "-1/16", "-1/128"],
    16: ["-4", "-1", "-1/4", "-1/8", "-1/32", "-1/128"],
}

@cache
def S(n, b):
    if b < 0 or b > n:
        return 0
    if n == 0:
        return 1
    return S(n-1, b-1) + b*S(n-1, b)

@cache
def unmarked_singletons(n, k, b, u):
    return comb(n-k, u)*sum(
        (-1)**j * comb(n-k-u, j) * S(n-u-j, b-u-j)
        for j in range(min(n-k-u, b-u)+1)
    )

def gamma(a):
    d = len(a)-1
    rem, g = a[:], []
    for i in range(d//2+1):
        g.append(rem[i])
        for j in range(d-2*i+1):
            rem[i+j] -= g[-1]*comb(d-2*i, j)
    assert not any(rem)
    return g

G = {}
for m in range(2, 19):
    H = {(1,1): [1]}
    for n in range(2,17):
        for k in range(n+1):
            # Combine (-x)^n with the contribution of the unique top flat.
            a = [(-1)**(n+1)]*n
            for b in range(1,n):
                d = n-b
                counts = Counter()
                for u in range(min(n-k,b)+1):
                    counts[b-u] += m**d * unmarked_singletons(n,k,b,u)
                for z in range(1,d+1):
                    choices = k if z == 1 else comb(n,z)
                    counts[b] += choices*S(n-z,b)*m**(d-z)
                for h,v in counts.items():
                    if v:
                        for i,c in enumerate(H[b,h]):
                            w = (-1)**(d+1)*v*c
                            for j in range(d+1):
                                a[i+j] += w
            assert a == a[::-1]
            assert a[0] == ((n-1)*(m-1)+k)*prod(1+j*m for j in range(n-1))
            H[n,k] = a
            if n >= 9:
                G[n,k,m] = gamma(a)

assert G[9,4,2] == [24324300,1699988622,13411022368,17561954496,2079866880]

# Each count for b >= 1 has m-degree <= n-b. Induction therefore gives
# deg_m H[n,k] <= n-1, coefficientwise, and the same bound for G[n,k].
# Thus n distinct m values suffice to prove an identity for this rank.
def shifted_coeffs(values):
    D = len(values)-1
    scale = factorial(D)
    coeff = [0]*(D+1)
    falling, row = [1], values[:]
    for j in range(D+1):
        w = row[0]*(scale//factorial(j))
        for i,c in enumerate(falling):
            coeff[i] += w*c
        falling = [a-j*b for a,b in zip([0]+falling, falling+[0])]
        row = [b-a for a,b in zip(row,row[1:])]
    assert all(c % scale == 0 for c in coeff)
    return [c//scale for c in coeff]  # ascending powers of m-2

def signed_value(g, point, sign):
    if point is None:
        return g[-1]  # leading coefficient, before the sign at -infinity
    a,b = point.numerator, point.denominator
    d = len(g)-1
    return sign*sum(c*a**i*b**(d-i) for i,c in enumerate(g))

y = sp.Symbol("y")
for n in seps:
    d = (n-1)//2
    for m in range(2,19):
        g0,g1 = G[n,0,m],G[n,1,m]
        for k in range(n+1):
            assert G[n,k,m] == [a+k*(b-a) for a,b in zip(g0,g1)], (n,k,m)

    points = list(map(Fraction,seps[n])) + [Fraction(0)]
    checks = [(None,1)] + [(s,(-1)**(d-i)) for i,s in enumerate(points,1)]
    stats = Counter()
    minima = []
    for k in (0,n):  # Affinity extends strict signs at the two endpoints to every k.
        for point,sign in checks:
            vals = [signed_value(G[n,k,m],point,sign) for m in range(2,n+2)]
            c = shifted_coeffs(vals)
            assert sum(a*16**i for i,a in enumerate(c)) == signed_value(G[n,k,18],point,sign)
            if c[0] > 0 and min(c) >= 0:
                stats["nonnegative shifted coefficients"] += 1
                minima.append(min(c))
            else:
                p = sp.Poly.from_list(c[::-1], y, domain=sp.ZZ)
                if c[0] > 0 and p.count_roots(0,sp.oo) == 0:
                    stats["positive by exact root count"] += 1
                else:
                    stats["not certified"] += 1
                    print("unresolved:",n,k,point,"signed coefficients:",c,flush=True)
    print("rank",n,"affine in k identically;",dict(stats),
          "minimum shifted coefficient among coefficient certificates:",min(minima,default=None),
          flush=True)
```
