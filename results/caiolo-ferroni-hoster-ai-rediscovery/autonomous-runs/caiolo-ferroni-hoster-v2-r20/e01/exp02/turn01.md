```python
from functools import cache
from math import comb
from sympy import ZZ
from sympy.polys.rings import ring

R, Q, S = ring("Q,S", ZZ)
zero, one = R.zero, R.one

def gamma(d, q, s):
    @cache
    def gaussian(n, k, side):
        if not 0 <= k <= n:
            return zero
        if k == 0 or k == n:
            return one
        t = (q, s)[side]
        return gaussian(n-1, k-1, side) + t**k * gaussian(n-1, k, side)

    @cache
    def sub(c, f, a, e, side):
        if not f:
            return zero if e else gaussian(c, a, side)
        if e:
            return gaussian(c-1, a-1, side)
        return (q, s)[side]**a * gaussian(c-1, a, side)

    types = sorted(((a, b, e) for e in (0, 1)
                    for a in range(e, d+e) for b in range(e, 4+e)
                    if (a, b, e) != (1, 1, 1)),
                   key=lambda u: (u[0]+u[1]-u[2], u))
    ranks = [a+b-e for a, b, e in types]
    assert len(types) == 8*d-1 and types[-1] == (d, 4, 1)
    inv, H = [], []
    for v, (c, h, f) in enumerate(types):
        rv = ranks[v]
        row = [zero]*v + [one]
        for k, (a, b, e) in enumerate(types[:v]):
            z = sub(c, f, a, e, 0) * sub(h, f, b, e, 1)
            if z:
                assert ranks[k] < rv
                for u, m in enumerate(inv[k]):
                    if m:
                        row[u] = row[u] - z*m
        inv.append(row)
        hv = [(-1)**rv * row[0]] + [zero]*max(0, rv-1)
        for u in range(v):
            j = rv-ranks[u]
            if j < 2 or not row[u]:
                continue
            w = (-1)**j * row[u]
            for i, hi in enumerate(H[u]):
                term = w*hi
                for shift in range(1, j):
                    hv[i+shift] = hv[i+shift] + term
        assert hv == hv[::-1]
        H.append(hv)

    n = ranks[-1]-1
    rem = H[-1][:]
    g = []
    for i in range(n//2+1):
        gi = rem[i]
        g.append(gi)
        for k in range(n-2*i+1):
            rem[i+k] = rem[i+k] - comb(n-2*i, k)*gi
    assert not any(rem)
    return g

def discriminant(g):
    if len(g) == 3:
        a, b, c = g
        return b*b-4*a*c
    a, b, c, d = g
    return b*b*c*c-4*a*c**3-4*d*b**3-27*d*d*a*a+18*a*b*c*d

def ev(p, q, s):
    return sum(int(c)*(q-2)**i*(s-2)**j for (i,j), c in p.items())

for d in (3, 4):
    g = gamma(d, Q+2, S+2)
    D = discriminant(g)
    print("d =", d, "using Q=q-2, S=s-2")
    for label, p in list(enumerate(g)) + [("discriminant", D)]:
        print(label, "bidegree", tuple(max(m[i] for m in p) for i in (0,1)),
              "terms", len(p), "negative coefficients", sum(c < 0 for c in p.values()),
              "least nonzero coefficient", min(p.values()), "constant", ev(p,2,2))
    for q,s in ((2,2),(2,3),(3,2)):
        print((d,q,s), "G ascending", [ev(p,q,s) for p in g], "disc", ev(D,q,s))
    if any(c < 0 for c in D.values()):
        orders = (2,3,4,5,7,8,9,11,13,16,19,23,27,32,49,64,81,125,
                  256,729,1024,65536,2**32)
        hit = next(((q,s) for q in orders for s in orders if ev(D,q,s)<0), None)
        print("negative-discriminant grid hit", hit)
        if hit:
            q,s = hit
            print("candidate", (d,q,s), [ev(p,q,s) for p in g], ev(D,q,s))
```
