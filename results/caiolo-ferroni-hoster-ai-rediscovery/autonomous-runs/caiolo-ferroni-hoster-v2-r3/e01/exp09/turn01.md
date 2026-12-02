```python
from math import prod
from fractions import Fraction
from functools import lru_cache
from sympy.polys.rings import ring
from sympy import QQ

R, t = ring("t", QQ)
types = [('I', 0)] + [z for r in range(1, 6)
                      for z in [('I', r), ('A', r-1)]] + [('T', 6)]
ranks = [i + (kind == 'A') for kind, i in types]

def divide(a, d):
    if isinstance(a, int):
        v, rem = divmod(a, d)
        assert not rem
        return v
    return a * QQ(1, d)

def gamma(s, q, U, V):
    @lru_cache(None)
    def gaussian(affine, i, j):
        b, B = (q, V) if affine else (s, U)
        return divide(prod(B-b**h for h in range(i, j)),
                      prod(b**j-b**h for h in range(i, j)))

    # Solve W H = Y for the top column modulo x^3 (Props. 4.6-4.7).
    # Removing the common (-1)^rank_difference leaves W_ij = N_ij [d+1]_x.
    h = [None]*len(types)
    h[-1] = (1, 0, 0)
    for a in range(len(types)-2, -1, -1):
        kind, i = types[a]
        D = 6-ranks[a]
        row = [int(e == D) for e in range(3)]
        for b in range(a+1, len(types)):
            other, j = types[b]
            d = ranks[b]-ranks[a]
            if other == 'T':
                N = 1
            elif d <= 0 or (kind == 'A' and other == 'I'):
                continue
            elif kind == other:
                N = gaussian(kind == 'A', i, j)
            else:
                N = divide(V*gaussian(True, i, j), q**j)
            v, w, z = h[b]
            row[0] -= N*v
            row[1] -= N*(w+v)
            row[2] -= N*(z+w+(v if d >= 2 else 0))
        h[a] = row
    a, b, c = h[0]
    return a, b-5*a, c-3*b+5*a

def discriminant(g):
    a, b, c = g
    return b*b-4*a*c

ss = (2, 3, 4, 5, 7, 8, 9, 16, 31, 127)
ns = (*range(5, 26), 32, 48, 80)
lo, hi, count = None, None, 0
for s in ss:
    for k in range(2, 13):
        q = s**k
        for n in ns:
            g = gamma(s, q, s**n, q**n)
            D = discriminant(g)
            assert min(g) > 0
            if D < 0:
                print("COUNTEREXAMPLE (s,k,n), gamma, Delta:", (s,k,n), g, D)
                raise SystemExit
            if (s,k,n) in ((2,2,5),(2,2,6),(2,3,5),(3,2,5)):
                print("example", (s,k,n), g, D)
            ratio = Fraction(D, g[1]**2)
            if lo is None or ratio < lo[0]:
                lo = ratio, (s,k,n)
            if hi is None or ratio > hi[0]:
                hi = ratio, (s,k,n)
            count += 1
print("grid", count, "minimum Delta/b^2", lo[1], float(lo[0]),
      "maximum", hi[1], float(hi[0]), flush=True)

# Exact positivity certificates on the whole ray U=s^5+t, t>=0.
for s in (2, 3, 4, 5, 8, 9, 16):
    certs = []
    for k in range(2, 9):
        U = s**5+t
        gs = gamma(s, s**k, U, U**k)
        P = discriminant(gs)
        assert P.get((0,), 0) == discriminant(gamma(s,s**k,s**5,s**(5*k)))
        nonpos = [i for i in range(10*k+1) if P.get((i,), 0) <= 0]
        certs.append((k, P.degree(), nonpos[:6]))
    print("s, (k, degree, first nonpositive coefficient indices):", s, certs, flush=True)
```
