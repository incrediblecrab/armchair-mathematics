```python
from collections import Counter
from fractions import Fraction
from itertools import accumulate
from math import comb, factorial

def gamma_rows(N):
    c = [0, 1]
    U = [None, [1]]
    for n in range(2, N + 1):
        c = [0] + [c[b-1] + (n-1)*c[b] for b in range(1, n)] + [1]
        D = n - 2
        h = [0] * (D + 1)
        delta = [0] * (D + 2)
        for b in range(1, n):
            for j, u in enumerate(U[b]):
                w = c[b] * u
                h[j] += w
                if n-b >= 2:
                    delta[j+1] += w
                    delta[j+n-b] -= w
        u = list(accumulate(delta))
        assert u.pop() == 0
        U.append(u)
        h = [v+w for v, w in zip(h, u)]
        assert h == h[::-1] and h[0] == factorial(n-1)
        g = []
        for j in range(D//2 + 1):
            g.append(h[j] - sum(v*comb(D-2*i, j-i) for i, v in enumerate(g)))
        assert all(v > 0 for v in g)
        yield n, h, g

def dyadic_sign(g, m, e):
    # Sign at z = -m * 2**e, using a positive power of two as denominator.
    v = g[-1]
    if e >= 0:
        t = m << e
        for a in reversed(g[:-1]):
            v = a - t*v
    else:
        shift = 0
        for a in reversed(g[:-1]):
            shift -= e
            v = (a << shift) - m*v
    return (v > 0) - (v < 0)

def certificate(g):
    degree = len(g)-1
    exps = [a.bit_length()-b.bit_length() for a,b in zip(g,g[1:])]
    lo, hi = min(exps)-1, max(exps)+1
    for k in range(7):
        points = [(Fraction(0), 1)]
        for e in range(lo, hi+1):
            for m in range(1 << k, 2 << k):
                s = dyadic_sign(g, m, e-k)
                if s and s != points[-1][1]:
                    points.append((-m * Fraction(2)**(e-k), s))
                    if len(points) == degree+1:
                        return k, points
    return None

levels = Counter()
total = 0
for n, h, g in gamma_rows(128):
    if n == 8:
        assert g == [5040, 147518, 416724, 85680]
    if n == 9:
        assert g == [40320, 2055688, 10985234, 7418160]
    if n < 10:
        continue
    cert = certificate(g)
    if cert is None:
        print("Needs square-free Sturm count:", n, "Gamma ascending:", g, flush=True)
        break
    k, points = cert
    levels[k] += 1
    total += len(g)-1
    if n == 10:
        print("K10 H* ascending:", h)
        print("K10 Gamma ascending:", g)
        print("K10 exact (point, sign):", [(str(p), s) for p,s in points])
    if n in (32, 64, 96, 128):
        print("Certified every n from 10 through", n,
              "; distinct negative Gamma roots in last case:", len(g)-1,
              "; total:", total, "; grid levels:", dict(levels), flush=True)
```
