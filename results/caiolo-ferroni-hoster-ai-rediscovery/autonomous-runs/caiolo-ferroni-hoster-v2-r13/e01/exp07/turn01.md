```python
from functools import cache
from math import gcd
from sympy import ZZ, primerange
from sympy.polys.rings import ring

R, u, v = ring("u,v", ZZ)
q = 2 + u
one, zero = R.one, R.zero

@cache
def gaussian(n, k):
    if k < 0 or k > n:
        return zero
    if k == 0 or k == n:
        return one
    return gaussian(n - 1, k - 1) + q**k * gaussian(n - 1, k)

@cache
def flag(n, ranks):
    if not ranks:
        return one
    k = ranks[-1]
    return gaussian(n, k) * flag(k, ranks[:-1])

@cache
def affine_count(a, k):
    # For one retained affine a-space: classify directions W by j=dim(W ∩ U).
    return sum((gaussian(a, j) * gaussian(6-a, k-j)
                * q**((a-j)*(k-j)) * q**(a-j)
                for j in range(max(0, k+a-6), min(a, k)+1)), zero)

def flag_count(a, ranks):
    total = flag(6, ranks)  # all members at infinity
    for i, r in enumerate(ranks):
        k = r - 1  # dimension of the smallest affine member
        total += (affine_count(a, k) * flag(k, ranks[:i])
                  * flag(7-r, tuple(s-r for s in ranks[i+1:])))
    return total

def endpoint_gamma(a):
    f = [flag_count(a, tuple(i+1 for i in range(6) if m >> i & 1))
         for m in range(64)]
    if a == 6:
        assert all(f[m] == flag(7, tuple(i+1 for i in range(6) if m >> i & 1))
                   for m in range(64))
    h = f[:]
    for i in range(6):
        for m in range(64):
            if m & (1 << i):
                h[m] -= h[m ^ (1 << i)]
    g = [zero]*4
    for s in range(32):  # stable subsets of ranks 1,...,5; complement in 1,...,6
        if not (s & (s << 1)):
            g[s.bit_count()] += h[63 ^ s]
    assert g[0] == q**(15+a)
    return g

def disc(g):
    d, c, b, a = g
    return b*b*c*c - 4*a*c**3 - 4*b**3*d - 27*a*a*d*d + 18*a*b*c*d

def at_p(poly, p):
    return sum(int(c)*(p-2)**i for (i,j), c in poly.items() if not j)

E = [endpoint_gamma(a) for a in range(7)]
for a in (2, 5, 0, 1, 3, 4):
    # At t=1 and t=p the affine sets are spaces of dimensions a and a+1.
    # Each W-coset count is constant or linear in t, hence so is gamma.
    # v=(t-1)/(p-t) represents the whole open interpolation, not just its ends.
    D = disc([A + v*B for A, B in zip(E[a], E[a+1])])
    print("a =", a, "quartic certificate in u=p-2, v=(t-1)/(p-t):")
    for j in range(5):
        row = {i:int(c) for (i,k),c in D.items() if k == j}
        print("  v^%d: degree %d, negative coefficients %d, constant %d" %
              (j, max(row, default=-1), sum(c < 0 for c in row.values()), row.get(0,0)))
    if any(c < 0 for c in D.values()):
        failures = []
        for p in primerange(2, 252):
            A, B = ([at_p(z,p) for z in G] for G in (E[a], E[a+1]))
            for t in range(1,p+1):
                g = [((p-t)*x + (t-1)*y)//(p-1) for x,y in zip(A,B)]
                if disc(g) <= 0:
                    failures.append((p,t,g,disc(g)))
                    break
            if failures:
                break
        print("  nonpositive integer discriminant through p=251:", failures)
    if a in (2,5):
        g = [(at_p(A,3)+at_p(B,3))//2 for A,B in zip(E[a],E[a+1])]
        scale = gcd(*g)
        print("  p=3,t=2: gamma =", g, "primitive discriminant =", disc([x//scale for x in g]))
```
