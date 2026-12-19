```python
from itertools import product
from math import gcd
import sympy as sp

x = sp.Symbol("x")

def adjacency(h):
    k = 4*h - 1
    return sp.Matrix(k, k, lambda i, j: int(h <= (j-i) % k <= k-h))

def canonical(w):
    return all(w <= v[i:] + v[:i] for v in (w, w[::-1]) for i in range(len(w)))

def spectra(A, w, period5):
    Q = A * sp.diag(*w)
    p = Q.charpoly(x).as_poly()
    if not period5:
        return [(p, 1)]
    T = sp.Matrix(5, 5, lambda i, j: sum(Q[i, j+5*t] for t in range(3)))
    p0 = T.charpoly(x).as_poly()
    p1, exact = p.exquo(p0).exsqrt() if hasattr(p, "exsqrt") else (None, False)
    if not exact:
        factors = p.exquo(p0).sqf_list()
        assert factors[0] == 1 and all(e % 2 == 0 for _, e in factors[1])
        p1 = sp.Poly(1, x)
        for f, e in factors[1]:
            p1 *= f**(e//2)
    assert p0 * p1**2 == p
    return [(p0, 1), (p1, 2)]

def bounds(polys, n, eps):
    lo = hi = sp.S.Zero
    for p, copies in polys:
        for (a, b), mult in p.intervals(eps=eps):
            lo += copies * mult * max(a, 0)**2
            hi += copies * mult * max(b, 0)**2
    return 9*lo/(4*n*n), 9*hi/(4*n*n)

def search(h, alphabet, period5=False):
    A = adjacency(h)
    k = A.rows
    bestlo = besthi = sp.S.Zero
    count = 0
    for v in product(alphabet, repeat=5 if period5 else k):
        if gcd(*v) != 1 or not canonical(v):
            continue
        w = v*3 if period5 else v
        ps = spectra(A, w, period5)
        lo, hi = bounds(ps, sum(w), sp.Rational(1, 256))
        if lo <= 1 <= hi:
            lo, hi = bounds(ps, sum(w), sp.Rational(1, 10**12))
        if hi >= 1:
            print("RECHECK", h, w, "9s+/(4n^2)", lo, hi,
                  [(p.as_expr(), m) for p, m in ps], flush=True)
        if lo > bestlo:
            bestlo, bestw = lo, v
        besthi = max(besthi, hi)
        count += 1
    scale = 10**6
    print("h,period,alphabet,orbits:", h, 5 if period5 else k, alphabet, count,
          "maximum 9s+/(4n^2) in millionths:",
          sp.floor(scale*bestlo), sp.ceiling(scale*besthi),
          "lower-bound witness:", bestw, flush=True)

search(2, (1, 2, 4, 8))
search(4, (1, 2, 4, 8, 16, 32), True)
search(3, (1, 4, 16))
search(4, (1, 16))
```
